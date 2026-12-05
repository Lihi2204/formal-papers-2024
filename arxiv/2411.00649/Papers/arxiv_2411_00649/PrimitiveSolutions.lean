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
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Int.Basic

/-!
# Positive, Primitive Solutions of $x^2 + zxy + y^2 = M$

This module formalizes Section 5.1 of Chris Busenhart, *Geometric Aspects to Diophantine Equations
of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

We prove uniqueness of positive primitive solutions for powers of a single non-special irregular
prime (`prop_3_miniatur`), verify the concrete example $x^2 + 6xy + y^2 = 49$
(`example_pos_sol_49`), establish primitivity and positive-solution existence for products of
distinct non-special irregular prime powers (`theo_4_miniatur_prim`, `theo_4_miniatur`), and prove
the main counting and obstruction theorem (`theo_main_count`,
`not_isPrimSolution_of_isRegularElem_dvd`, `theo_main`) for
$M = q_1^{r_1} q_2^{r_2} \prod_{l=1}^n p_l^{k_l}$.

## Main declarations

- `Papers.«arxiv-2411.00649».prop_3_miniatur`: existence and uniqueness of the positive primitive
  solution pair to $x^2 + zxy + y^2 = p^k$ for a non-special irregular prime $p$ with $p^k > 0$.
- `Papers.«arxiv-2411.00649».example_pos_sol_49`: explicit verification of the unique positive
  primitive solution pair $\{2, 3\}$ to $x^2 + 6xy + y^2 = 49$.
- `Papers.«arxiv-2411.00649».theo_4_miniatur_prim`, `Papers.«arxiv-2411.00649».theo_4_miniatur`,
  `Papers.«arxiv-2411.00649».counterexample_theo_4_miniatur_neg_M`: primitivity of
  $\prod_{l=1}^n \alpha_l^{k_l}$, positive-solution existence when the product is positive, and a
  counterexample when the product is negative.
- `Papers.«arxiv-2411.00649».nat_ceil_two_zpow_sub_one`: arithmetic identity
  $\lceil 2^{n-1} \rceil = 2^{n-1}$ (in $\mathbb{N}$, equal to $1$ at $n = 0$).
- `Papers.«arxiv-2411.00649».theo_main_count`,
  `Papers.«arxiv-2411.00649».not_isPrimSolution_of_isRegularElem_dvd`,
  `Papers.«arxiv-2411.00649».theo_main`: exact count $\lceil 2^{n-1} \rceil$ of positive primitive
  solution pairs and non-existence obstructions for special prime squares and regular prime
  divisors in UFDs.

## Source correspondence

- Section 5.1, Prop. 5.1 (`\label{prop_3_miniatur}`, line 3199): `prop_3_miniatur`.
- Section 5.1, Ex. 5.2 (`\label{example_pos_sol_49}`, line 3232): `example_pos_sol_49`.
- Section 5.1, Prop. 5.3 (`\label{theo_4_miniatur}`, line 3333): `theo_4_miniatur_prim`,
  `theo_4_miniatur`, `counterexample_theo_4_miniatur_neg_M`.
- Section 5.1, Thm. 5.4 (`\label{theo_main}`, line 3350): `nat_ceil_two_zpow_sub_one`,
  `theo_main_count`, `not_isPrimSolution_of_isRegularElem_dvd`, `theo_main`.

## Formalization notes

- In Proposition 5.3 (`\label{theo_4_miniatur}`, line 3333 of `arXiv:2411.00649v1`), negative
  irregular non-special primes $p_l = \alpha_l \overline{\alpha_l}$ are permitted without requiring
  $M = \prod_{l=1}^n p_l^{k_l} > 0$. For $z = 6, n = 1, k_1 = 1, p_1 = -7, \alpha_1 = 4 - i_6$,
  we have $M = -7 < 0$ and $x^2 + 6xy + y^2 \ge 0$ for all $x, y \ge 0$, so no positive solution
  exists (`counterexample_theo_4_miniatur_neg_M`). Primitivity holds unconditionally
  (`theo_4_miniatur_prim`), and existence (and uniqueness of the unit for $n \ge 1$) of a positive
  primitive solution holds under the positivity assumption $0 < \prod_{l=1}^n p_l^{k_l}$
  (`theo_4_miniatur`).
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Private algebraic and arithmetic helpers -/

private theorem norm_pow_zRing {z : ℤ} (α : ZRing z) (k : ℕ) : (α ^ k).norm = α.norm ^ k :=
  map_pow QuadraticAlgebra.norm α k

private theorem norm_finset_prod_zRing {z : ℤ} {ι : Type*} (s : Finset ι) (f : ι → ZRing z) :
    (∏ i ∈ s, f i).norm = ∏ i ∈ s, (f i).norm :=
  map_prod QuadraticAlgebra.norm f s

private theorem star_finset_prod_zRing {z : ℤ} {ι : Type*} (s : Finset ι) (f : ι → ZRing z) :
    star (∏ i ∈ s, f i) = ∏ i ∈ s, star (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, star_mul', ih]

private theorem prime_dvd_finset_prod {R : Type*} [CommRing R] {ι : Type*}
    {p : R} (hp : Prime p) {s : Finset ι} {f : ι → R} (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private theorem isPrimSolution_unit_mul_iff {z M : ℤ} {α : ZRing z} (ε : (ZRing z)ˣ) :
    IsPrimSolution z M ((ε : ZRing z) * α) ↔
      IsPrimSolution z M α ∧ (ε : ZRing z).norm = 1 ∨
      IsPrimSolution z (-M) α ∧ (ε : ZRing z).norm = -1 := by
  have hcop_iff : IsCoprime ((ε : ZRing z) * α).re ((ε : ZRing z) * α).im ↔
      IsCoprime α.re α.im := by
    have hmul : ∀ (u : (ZRing z)ˣ) (β : ZRing z),
        IsCoprime β.re β.im → IsCoprime ((u : ZRing z) * β).re ((u : ZRing z) * β).im := by
      intro u β hβ
      rw [Int.isCoprime_iff_gcd_eq_one] at hβ ⊢
      let d : ℕ := Int.gcd ((u : ZRing z) * β).re ((u : ZRing z) * β).im
      have hd_dvd : ((d : ℤ) : ZRing z) ∣ (u : ZRing z) * β :=
        (lem_trinity_divisability.2.2 d _).mpr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
      obtain ⟨γ, hγ⟩ := hd_dvd
      have hd_dvd_β : ((d : ℤ) : ZRing z) ∣ β := by
        refine ⟨((u⁻¹ : (ZRing z)ˣ) : ZRing z) * γ, ?_⟩
        calc β = (((u⁻¹ * u : (ZRing z)ˣ) : ZRing z)) * β := by simp
          _ = ((u⁻¹ : (ZRing z)ˣ) : ZRing z) * ((u : ZRing z) * β) := by
              rw [Units.val_mul, mul_assoc]
          _ = ((u⁻¹ : (ZRing z)ˣ) : ZRing z) * (((d : ℤ) : ZRing z) * γ) := by rw [hγ]
          _ = ((d : ℤ) : ZRing z) * (((u⁻¹ : (ZRing z)ˣ) : ZRing z) * γ) := by ring
      obtain ⟨hre, him⟩ := (lem_trinity_divisability.2.2 d β).mp hd_dvd_β
      have hd1 : d ∣ 1 := by
        have h1 : d ∣ Int.gcd β.re β.im := Int.dvd_gcd hre him
        rwa [hβ] at h1
      exact Nat.eq_one_of_dvd_one hd1
    refine ⟨fun h ↦ ?_, hmul ε α⟩
    have h' := hmul ε⁻¹ ((ε : ZRing z) * α) h
    have heq : ((ε⁻¹ : (ZRing z)ˣ) : ZRing z) * ((ε : ZRing z) * α) = α := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rwa [heq] at h'
  rw [isPrimSolution_iff, isPrimSolution_iff, isPrimSolution_iff, Nz_lemma_mul, hcop_iff]
  rcases isUnit_zRing_iff.mp ε.isUnit with h1 | hm1
  · simp [h1]
  · rw [hm1]
    exact ⟨fun ⟨hn, hc⟩ ↦ Or.inr ⟨⟨by linarith, hc⟩, rfl⟩,
      fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ by omega) (fun ⟨⟨hn, hc⟩, _⟩ ↦ ⟨by linarith, hc⟩)⟩

private theorem isPosPrimSolution_iff_pos_and_prim {z M : ℤ} {α : ZRing z} :
    IsPosPrimSolution z M α ↔ IsPosSolution z M α ∧ IsPrimSolution z M α := by
  simp only [isPosPrimSolution_iff, isPosSolution_iff, isPrimSolution_iff]
  tauto

private theorem isPrimSolution_unit_mul_of_norm_eq {z M : ℤ} {α : ZRing z} {ε : (ZRing z)ˣ}
    (hprim : IsPrimSolution z M α) (hnorm : ((ε : ZRing z) * α).norm = M) :
    IsPrimSolution z M ((ε : ZRing z) * α) := by
  have hM : α.norm = M := (isPrimSolution_iff.mp hprim).1
  rw [isPrimSolution_unit_mul_iff]
  rcases isUnit_zRing_iff.mp ε.isUnit with h1 | hm1
  · exact Or.inl ⟨hprim, h1⟩
  · right
    rw [Nz_lemma_mul, hm1, hM] at hnorm
    have hM0 : M = 0 := by linarith
    refine ⟨?_, hm1⟩
    rw [hM0, neg_zero]
    rwa [hM0] at hprim

private theorem not_associated_pos_nat_of_isPrimSolution {z M : ℤ} {α : ZRing z}
    (hM : 1 < M) (hprim : IsPrimSolution z M α) :
    ¬∃ k : ℕ, 0 < k ∧ Associated α (k : ZRing z) := by
  rintro ⟨k, hk, u, hu⟩
  obtain ⟨hnorm, hcop⟩ := isPrimSolution_iff.mp hprim
  have hk_dvd : ((k : ℤ) : ZRing z) ∣ α := by
    refine ⟨((u⁻¹ : (ZRing z)ˣ) : ZRing z), ?_⟩
    calc α = α * (((u * u⁻¹ : (ZRing z)ˣ) : ZRing z)) := by simp
      _ = (α * (u : ZRing z)) * ((u⁻¹ : (ZRing z)ˣ) : ZRing z) := by
          rw [Units.val_mul, mul_assoc]
      _ = ((k : ℤ) : ZRing z) * ((u⁻¹ : (ZRing z)ˣ) : ZRing z) := by
          rw [hu, Int.cast_natCast]
  obtain ⟨hre, him⟩ := (lem_trinity_divisability.2.2 k α).mp hk_dvd
  have hku : IsUnit (k : ℤ) := hcop.isUnit_of_dvd' hre him
  have hk1 : k = 1 := by
    rcases Int.isUnit_iff.mp hku with h | h <;> omega
  have hnorm_u : (α * (u : ZRing z)).norm = 1 := by
    rw [hu, hk1, Nat.cast_one, QuadraticAlgebra.norm_one]
  rw [Nz_lemma_mul, hnorm] at hnorm_u
  rcases isUnit_zRing_iff.mp u.isUnit with h1 | hm1 <;> nlinarith

private theorem isPosPrimSolution_mirrorConj {z M : ℤ} {α : ZRing z}
    (h : IsPosPrimSolution z M α) : IsPosPrimSolution z M (mirrorConj α) := by
  obtain ⟨hnorm, hre, him, hcop⟩ := isPosPrimSolution_iff.mp h
  exact isPosPrimSolution_iff.mpr
    ⟨by rw [norm_mirrorConj, hnorm], by simpa using him, by simpa using hre, by
      simpa using hcop.symm⟩

private theorem not_associated_of_norm_natAbs_ne {z : ℤ} {α β : ZRing z}
    (hne : α.norm.natAbs ≠ β.norm.natAbs) : ¬Associated α β := by
  rintro ⟨u, rfl⟩
  apply hne
  rw [Nz_lemma_mul, Int.natAbs_mul]
  rcases isUnit_zRing_iff.mp u.isUnit with h1 | hm1
  · simp [h1]
  · simp [hm1]

private theorem not_dvd_of_prime_norm_natAbs_ne {z : ℤ} {α β : ZRing z}
    (hα : Prime α.norm) (hβ : Prime β.norm) (hne : α.norm.natAbs ≠ β.norm.natAbs) :
    ¬(α ∣ β) := by
  rintro ⟨γ, hγ⟩
  have hnat : β.norm.natAbs = α.norm.natAbs * γ.norm.natAbs := by
    rw [hγ, Nz_lemma_mul, Int.natAbs_mul]
  have hα_nat : Nat.Prime α.norm.natAbs := Int.prime_iff_natAbs_prime.mp hα
  have hβ_nat : Nat.Prime β.norm.natAbs := Int.prime_iff_natAbs_prime.mp hβ
  rcases (Nat.dvd_prime hβ_nat).mp ⟨γ.norm.natAbs, hnat⟩ with h1 | heq
  · exact hα_nat.ne_one h1
  · exact hne heq

private theorem prime_dvd_pow_of_prime_dvd_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    {π a b : R} (hπ : Prime π) (hnot : ¬(π ∣ a)) :
    ∀ k : ℕ, π ^ k ∣ a * b → π ^ k ∣ b := by
  intro k
  induction k generalizing b with
  | zero => intro _; rw [pow_zero]; exact one_dvd b
  | succ m ih =>
    intro h
    have h1 : π ∣ a * b := dvd_trans ⟨π ^ m, by ring⟩ h
    obtain ⟨b', rfl⟩ := (hπ.dvd_or_dvd h1).resolve_left hnot
    have hm : π ^ m ∣ a * b' := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, mul_left_cancel₀ hπ.ne_zero ?_⟩
      calc π * (a * b') = a * (π * b') := by ring
        _ = π ^ (m + 1) * c := hc
        _ = π * (π ^ m * c) := by ring
    obtain ⟨d, hd⟩ := ih hm
    exact ⟨d, by rw [hd]; ring⟩

private theorem not_dvd_star_of_not_isSpecialElem {z p : ℤ} {α : ZRing z}
    (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p) (hα : (p : ZRing z) = α * star α) :
    ¬(α ∣ star α) ∧ ¬(star α ∣ α) := by
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  have hpos : 0 < p.natAbs := Int.natAbs_pos.mpr (isIrregularElem_iff.mp hp).1.ne_zero
  have hna : ¬Associated α (star α) := fun ha ↦ hns (isSpecialElem_iff.mpr ⟨hp, α, hα, ha⟩)
  refine ⟨fun ⟨u, hu⟩ ↦ hna ⟨?_, ?_⟩, fun ⟨u, hu⟩ ↦ hna (Associated.symm ⟨?_, ?_⟩)⟩
  · have hnat : p.natAbs = p.natAbs * u.norm.natAbs := by
      have := congrArg (fun x : ZRing z ↦ x.norm.natAbs) hu
      rwa [(Nz_lemma_conj α).2, hnorm, Nz_lemma_mul, hnorm, Int.natAbs_mul] at this
    have hu1 : u.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    exact (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hu1)).unit
  · exact hu.symm
  · have hnat : p.natAbs = p.natAbs * u.norm.natAbs := by
      have := congrArg (fun x : ZRing z ↦ x.norm.natAbs) hu
      rwa [Nz_lemma_mul, (Nz_lemma_conj α).2, hnorm, Int.natAbs_mul] at this
    have hu1 : u.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    exact (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hu1)).unit
  · exact hu.symm

private theorem dvd_or_star_dvd_pow {z p : ℤ} {α β : ZRing z}
    (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p)
    (hα : (p : ZRing z) = α * star α) (hcop : IsCoprime β.re β.im) :
    ∀ k : ℕ, (p : ZRing z) ^ k ∣ β * star β → α ^ k ∣ β ∨ (star α) ^ k ∣ β := by
  have : IsDomain (ZRing z) := hp.isDomain
  obtain ⟨hpα, hpαs⟩ := prime_of_isIrregularElem_of_mul_star hp hα
  have hnot_both : ¬(α ∣ β ∧ star α ∣ β) := by
    rintro ⟨⟨γ₁, hγ₁⟩, hstar⟩
    rw [hγ₁] at hstar
    obtain ⟨γ₂, rfl⟩ := (hpαs.dvd_or_dvd hstar).resolve_left
      (not_dvd_star_of_not_isSpecialElem hp hns hα).2
    have hp_dvd : (p : ZRing z) ∣ β := ⟨γ₂, by rw [hγ₁, hα]; ring⟩
    obtain ⟨hre, him⟩ := (lem_trinity_divisability.2.2 p β).mp hp_dvd
    exact (isIrregularElem_iff.mp hp).1.not_isUnit (hcop.isUnit_of_dvd' hre him)
  have hstar_dvd_iff : ∀ {x y : ZRing z}, star x ∣ star y ↔ x ∣ y := fun {x y} ↦
    ⟨fun ⟨c, hc⟩ ↦ ⟨star c, by
      calc y = star (star y) := (star_star y).symm
        _ = star (star x * c) := by rw [hc]
        _ = x * star c := by rw [star_mul', star_star]⟩,
     fun ⟨c, hc⟩ ↦ ⟨star c, by rw [hc, star_mul']⟩⟩
  intro k hk
  have hk' : α ^ k * (star α) ^ k ∣ β * star β := by rwa [hα, mul_pow] at hk
  have hαk : α ^ k ∣ β * star β := dvd_trans (dvd_mul_right _ _) hk'
  have hαsk : (star α) ^ k ∣ β * star β := dvd_trans (dvd_mul_left _ _) hk'
  by_cases h1 : α ∣ β
  · left
    have hnot_α_starβ : ¬(α ∣ star β) := fun h2 ↦
      hnot_both ⟨h1, by simpa [star_star] using hstar_dvd_iff.mpr h2⟩
    rw [mul_comm β (star β)] at hαk
    exact prime_dvd_pow_of_prime_dvd_mul_pow hpα hnot_α_starβ k hαk
  · right
    have hnot_star_starβ : ¬(star α ∣ star β) := fun h2 ↦ h1 (hstar_dvd_iff.mp h2)
    rw [mul_comm β (star β)] at hαsk
    exact prime_dvd_pow_of_prime_dvd_mul_pow hpαs hnot_star_starβ k hαsk

private theorem isPrimSolution_pow_of_not_isSpecialElem {z p : ℤ} {k : ℕ} {α : ZRing z}
    (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p) (hα : (p : ZRing z) = α * star α) :
    IsPrimSolution z (p ^ k) (α ^ k) := by
  have : IsDomain (ZRing z) := hp.isDomain
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  refine isPrimSolution_iff.mpr ⟨by rw [norm_pow_zRing, hnorm], ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  let g : ℕ := Int.gcd (α ^ k).re (α ^ k).im
  have hq_prime : Nat.Prime g.minFac := Nat.minFac_prime hne
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_re : (g.minFac : ℤ) ∣ (α ^ k).re :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_left _ _)
  have hq_dvd_im : (g.minFac : ℤ) ∣ (α ^ k).im :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_right _ _)
  have hq_dvd_norm : (g.minFac : ℤ) ^ 2 ∣ p ^ k := by
    have := lem_trinity_divisability.2.1 (g.minFac : ℤ) (α ^ k) ⟨hq_dvd_re, hq_dvd_im⟩
    rwa [norm_pow_zRing, hnorm] at this
  have hq_dvd_pk : g.minFac ∣ p.natAbs ^ k := by
    have h1 : (g.minFac : ℤ) ∣ p ^ k := dvd_trans (dvd_pow_self _ (by decide)) hq_dvd_norm
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
  have hq_eq_p : g.minFac = p.natAbs := by
    have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp hp).1
    exact (Nat.dvd_prime hp_nat).mp (hq_prime.dvd_of_dvd_pow hq_dvd_pk)
      |>.resolve_left hq_prime.ne_one
  have hp_dvd_αk : (p : ZRing z) ∣ α ^ k := by
    refine (lem_trinity_divisability.2.2 p (α ^ k)).mpr ⟨?_, ?_⟩
    · rw [← Int.natAbs_dvd, ← hq_eq_p]; exact hq_dvd_re
    · rw [← Int.natAbs_dvd, ← hq_eq_p]; exact hq_dvd_im
  have hstar_dvd : star α ∣ α ^ k := dvd_trans ⟨α, by rw [hα, mul_comm]⟩ hp_dvd_αk
  obtain ⟨_, hpαs⟩ := prime_of_isIrregularElem_of_mul_star hp hα
  exact (not_dvd_star_of_not_isSpecialElem hp hns hα).2 (hpαs.dvd_of_dvd_pow hstar_dvd)

private theorem abs_special_ne_abs_nonSpecial {z q p : ℤ} {α : ZRing z}
    (hq : IsSpecialElem z q) (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p)
    (hα : (p : ZRing z) = α * star α) :
    |q| ≠ |p| := by
  intro habs
  rcases abs_eq_abs.mp habs with rfl | rfl
  · exact hns hq
  · have hp_type1 : IsTypeIElem z (-p) := hq.isTypeIElem
    have hmp_type1 : IsTypeIElem z p :=
      isTypeIElem_iff.mpr ⟨hp, isRepresented_iff.mpr ⟨α, intCast_eq_mul_star_iff.mp hα⟩⟩
    have hz3 : z = -3 ∨ z = 3 := (coro_solvability_pm_p hp).mp ⟨hmp_type1, hp_type1⟩
    have hspec_all := (theorem_special_primes z).2.1 (by simpa using hz3)
    have hq_pm5 : -p = -5 ∨ -p = 5 := (hspec_all (-p)).mp hq
    exact hns ((hspec_all p).mpr (by omega))

private theorem prime_pow_finset_prod_dvd {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    {s : Finset ι} {π : ι → R} {e : ι → ℕ} {γ : R}
    (hprime : ∀ i ∈ s, Prime (π i))
    (hnonassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬Associated (π i) (π j))
    (hdvd : ∀ i ∈ s, π i ^ e i ∣ γ) :
    (∏ i ∈ s, π i ^ e i) ∣ γ := by
  classical
  induction s using Finset.induction_on generalizing γ with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨γ', rfl⟩ := hdvd a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha]
    refine mul_dvd_mul_left (π a ^ e a) (ih (fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hnonassoc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      fun i hi ↦ ?_)
    have hnot : ¬(π i ∣ π a) := fun ⟨u, hu⟩ ↦ by
      have hpa := hprime a (Finset.mem_insert_self a t)
      have hpi := hprime i (Finset.mem_insert_of_mem hi)
      rcases hpa.irreducible.isUnit_or_isUnit hu with hui | ⟨v, rfl⟩
      · exact hpi.not_isUnit hui
      · exact hnonassoc i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a t)
          (fun heq ↦ ha (heq ▸ hi)) ⟨v, hu.symm⟩
    have hnot_pow : ¬(π i ∣ π a ^ e a) := fun h ↦
      hnot ((hprime i (Finset.mem_insert_of_mem hi)).dvd_of_dvd_pow h)
    exact prime_dvd_pow_of_prime_dvd_mul_pow
      (hprime i (Finset.mem_insert_of_mem hi)) hnot_pow (e i)
      (hdvd i (Finset.mem_insert_of_mem hi))

/-! ### Section 5.1: Single prime power (`prop_3_miniatur`) and Example (`example_pos_sol_49`) -/

/-- Existence and uniqueness of the positive primitive solution to $x^2 + zxy + y^2 = p^k$ for a
non-special irregular prime $p = \alpha \overline{\alpha}$ with $p^k > 0$
(`\label{prop_3_miniatur}`). -/
theorem prop_3_miniatur {z p : ℤ} {k : ℕ} {α : ZRing z}
    (hz : 0 ≤ z) (hk : 1 ≤ k) (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p)
    (hα : (p : ZRing z) = α * star α) (hpk : 0 < p ^ k) :
    (∃! ε : (ZRing z)ˣ, IsPosPrimSolution z (p ^ k) ((ε : ZRing z) * α ^ k)) ∧
    (∀ ε : (ZRing z)ˣ, IsPosPrimSolution z (p ^ k) ((ε : ZRing z) * α ^ k) →
      posPrimSolPairs z (p ^ k) = {solPair ((ε : ZRing z) * α ^ k)}) ∧
    (posPrimSolPairs z (p ^ k)).ncard = 1 := by
  have : IsDomain (ZRing z) := hp.isDomain
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp hp).1
  have hpk_gt1 : 1 < p ^ k := by
    have habs : 1 < (p ^ k).natAbs := by
      rw [Int.natAbs_pow]; exact one_lt_pow₀ hp_nat.one_lt (by omega)
    omega
  have hprim_αk : IsPrimSolution z (p ^ k) (α ^ k) :=
    isPrimSolution_pow_of_not_isSpecialElem hp hns hα
  have hsol_αk : IsDiophantineSolution z (p ^ k) (α ^ k) :=
    isDiophantineSolution_iff.mpr (isPrimSolution_iff.mp hprim_αk).1
  obtain ⟨ε₀, hε₀_pos, hε₀_uniq⟩ := ((coro_pos_sol hz hpk).2 (α ^ k) hsol_αk).2.2
    (not_associated_pos_nat_of_isPrimSolution hpk_gt1 hprim_αk)
  have hε₀_pp : IsPosPrimSolution z (p ^ k) ((ε₀ : ZRing z) * α ^ k) :=
    isPosPrimSolution_iff_pos_and_prim.mpr
      ⟨hε₀_pos, isPrimSolution_unit_mul_of_norm_eq hprim_αk (isPosSolution_iff.mp hε₀_pos).1⟩
  have huniq_ε : ∃! ε : (ZRing z)ˣ, IsPosPrimSolution z (p ^ k) ((ε : ZRing z) * α ^ k) :=
    ⟨ε₀, hε₀_pp, fun ε hε ↦ hε₀_uniq ε (isPosPrimSolution_iff_pos_and_prim.mp hε).1⟩
  have hset_eq : ∀ ε : (ZRing z)ˣ, IsPosPrimSolution z (p ^ k) ((ε : ZRing z) * α ^ k) →
      posPrimSolPairs z (p ^ k) = {solPair ((ε : ZRing z) * α ^ k)} := by
    intro ε hε
    rw [hε₀_uniq ε (isPosPrimSolution_iff_pos_and_prim.mp hε).1]
    ext s
    simp only [mem_posPrimSolPairs_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨(ε₀ : ZRing z) * α ^ k, hε₀_pp, h.symm⟩⟩
    rintro ⟨β, hβ, rfl⟩
    obtain ⟨hβ_norm, _, _, hβ_cop⟩ := isPosPrimSolution_iff.mp hβ
    have hprod : β * star β = (p : ZRing z) ^ k := by
      rw [← Int.cast_pow, intCast_eq_mul_star_iff.mpr hβ_norm]
    have hfrom_dvd : ∀ {γ : ZRing z}, IsPosPrimSolution z (p ^ k) γ → α ^ k ∣ γ →
        γ = (ε₀ : ZRing z) * α ^ k := by
      intro γ hγ ⟨u, hu⟩
      have hu_norm : u.norm = 1 := by
        have h1 : γ.norm = (α ^ k).norm * u.norm := by rw [hu, Nz_lemma_mul]
        rw [(isPosPrimSolution_iff.mp hγ).1, norm_pow_zRing, hnorm] at h1
        exact mul_left_cancel₀ hpk.ne' (by linarith)
      obtain ⟨v, hv⟩ := isUnit_zRing_iff.mpr (Or.inl hu_norm)
      have hγ_eq : γ = (v : ZRing z) * α ^ k := by rw [hu, hv, mul_comm]
      have hv_pos : IsPosSolution z (p ^ k) ((v : ZRing z) * α ^ k) := by
        rw [← hγ_eq]; exact (isPosPrimSolution_iff_pos_and_prim.mp hγ).1
      rw [hγ_eq, hε₀_uniq v hv_pos]
    rcases dvd_or_star_dvd_pow hp hns hα hβ_cop k ⟨1, by rw [mul_one, hprod]⟩ with hαd | hsd
    · rw [hfrom_dvd hβ hαd]
    · obtain ⟨c, hc⟩ := hsd
      have hα_dvd_mirror : α ^ k ∣ mirrorConj β := ⟨(ω : ZRing z) * star c, by
        calc mirrorConj β = (ω : ZRing z) * star β := lemma_mirror β
          _ = (ω : ZRing z) * star ((star α) ^ k * c) := by rw [hc]
          _ = (ω : ZRing z) * (α ^ k * star c) := by rw [star_mul', star_pow, star_star]
          _ = α ^ k * ((ω : ZRing z) * star c) := by ring⟩
      rw [← solPair_mirrorConj β, hfrom_dvd (isPosPrimSolution_mirrorConj hβ) hα_dvd_mirror]
  exact ⟨huniq_ε, hset_eq, by rw [hset_eq ε₀ hε₀_pp, Set.ncard_singleton]⟩

/-- Concrete verification for $x^2 + 6xy + y^2 = 49$: at $z = 6$ and $\alpha = 4 - i_6$, $-7$ is a
non-special irregular prime with $-7 = \alpha \overline{\alpha}$, $\alpha^2 = 15 - 2i_6$,
$i_6 \alpha^2 = 2 + 3i_6$, $\overline{\alpha}^2 = 3 + 2i_6$, and the unique positive primitive
solution pair to $x^2 + 6xy + y^2 = 49$ is $\{2, 3\}$. -/
theorem example_pos_sol_49 :
    let α : ZRing 6 := ⟨4, -1⟩
    IsIrregularElem 6 (-7) ∧ ¬IsSpecialElem 6 (-7) ∧ ((-7 : ℤ) : ZRing 6) = α * star α ∧
    α ^ 2 = ⟨15, -2⟩ ∧ (ω : ZRing 6) * α ^ 2 = ⟨2, 3⟩ ∧ (star α) ^ 2 = ⟨3, 2⟩ ∧
    IsPosPrimSolution 6 49 ⟨2, 3⟩ ∧ IsPosPrimSolution 6 49 ⟨3, 2⟩ ∧
    posPrimSolPairs 6 49 = {s(2, 3)} := by
  dsimp only
  let α : ZRing 6 := ⟨4, -1⟩
  have hirr : IsIrregularElem 6 (-7) := example_z6_pm3_pm7.2.1
  have hns : ¬IsSpecialElem 6 (-7) := by
    rw [(theorem_special_primes 6).1 (by decide) (-7)]
    rintro ⟨h | h, _⟩ <;> omega
  have hα : ((-7 : ℤ) : ZRing 6) = α * star α := by decide
  have hα2 : α ^ 2 = ⟨15, -2⟩ := by decide
  have hωα2 : (ω : ZRing 6) * α ^ 2 = ⟨2, 3⟩ := by decide
  have hstar2 : (star α) ^ 2 = ⟨3, 2⟩ := by decide
  have hpp23 : IsPosPrimSolution 6 49 ⟨2, 3⟩ := isPosPrimSolution_iff.mpr
    ⟨by decide, by decide, by decide, by rw [Int.isCoprime_iff_gcd_eq_one]; decide⟩
  have hpp32 : IsPosPrimSolution 6 49 ⟨3, 2⟩ := isPosPrimSolution_iff.mpr
    ⟨by decide, by decide, by decide, by rw [Int.isCoprime_iff_gcd_eq_one]; decide⟩
  have hset : posPrimSolPairs 6 49 = {s(2, 3)} := by
    have hprop := (prop_3_miniatur (z := 6) (p := -7) (k := 2) (α := α)
      (by decide) (by decide) hirr hns hα (by decide)).2.1 (unitOmega 6)
    have hmul : ((unitOmega 6 : (ZRing 6)ˣ) : ZRing 6) * α ^ 2 = ⟨2, 3⟩ := by
      rw [val_unitOmega]; exact hωα2
    rw [show (-7 : ℤ) ^ (2 : ℕ) = 49 by decide, hmul] at hprop
    simpa [solPair_def] using hprop hpp23
  exact ⟨hirr, hns, hα, hα2, hωα2, hstar2, hpp23, hpp32, hset⟩

/-! ### Section 5.1: Products of non-special irregular prime powers (`theo_4_miniatur`) -/

/-- Unconditional primitivity of products of non-special irregular prime factors: for any
$z \in \mathbb{Z}$ and pairwise $|p_i|$-distinct non-special irregular primes
$p_i = \alpha_i \overline{\alpha_i}$, the product $\prod_i \alpha_i^{k_i}$ is a primitive solution
to $x^2 + zxy + y^2 = \prod_i p_i^{k_i}$. -/
theorem theo_4_miniatur_prim {z : ℤ} {n : ℕ} (k : Fin n → ℕ) {p : Fin n → ℤ}
    {α : Fin n → ZRing z}
    (hp : ∀ i, IsIrregularElem z (p i)) (hns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|)) :
    IsPrimSolution z (∏ i, p i ^ k i) (∏ i, α i ^ k i) := by
  have hnorm_i : ∀ i, (α i).norm = p i := fun i ↦ intCast_eq_mul_star_iff.mp (hα i)
  have hnorm : (∏ i, α i ^ k i).norm = ∏ i, p i ^ k i := by
    rw [norm_finset_prod_zRing]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow_zRing, hnorm_i i]
  refine isPrimSolution_iff.mpr ⟨hnorm, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  let β : ZRing z := ∏ i, α i ^ k i
  let g : ℕ := Int.gcd β.re β.im
  have hq_prime : Nat.Prime g.minFac := Nat.minFac_prime hne
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_re : (g.minFac : ℤ) ∣ β.re :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_left _ _)
  have hq_dvd_im : (g.minFac : ℤ) ∣ β.im :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_right _ _)
  have hq_dvd_norm : (g.minFac : ℤ) ^ 2 ∣ ∏ i, p i ^ k i := by
    have := lem_trinity_divisability.2.1 (g.minFac : ℤ) β ⟨hq_dvd_re, hq_dvd_im⟩
    rwa [hnorm] at this
  have hq_int_prime : Prime (g.minFac : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)
  obtain ⟨i₀, _, hi₀_dvd⟩ := prime_dvd_finset_prod hq_int_prime
    (dvd_trans (dvd_pow_self _ (by decide)) hq_dvd_norm)
  have hpi₀_nat : Nat.Prime (p i₀).natAbs :=
    Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (hp i₀)).1
  have hq_eq : g.minFac = (p i₀).natAbs :=
    (Nat.dvd_prime hpi₀_nat).mp
      (by simpa using Int.natAbs_dvd_natAbs.mpr (hq_int_prime.dvd_of_dvd_pow hi₀_dvd))
      |>.resolve_left hq_prime.ne_one
  have hp_dvd_β : (p i₀ : ZRing z) ∣ β := by
    refine (lem_trinity_divisability.2.2 (p i₀) β).mpr ⟨?_, ?_⟩
    · rw [← Int.natAbs_dvd, ← hq_eq]; exact hq_dvd_re
    · rw [← Int.natAbs_dvd, ← hq_eq]; exact hq_dvd_im
  have : IsDomain (ZRing z) := (hp i₀).isDomain
  obtain ⟨_, hp_star⟩ := prime_of_isIrregularElem_of_mul_star (hp i₀) (hα i₀)
  obtain ⟨j, _, hj_dvd⟩ := prime_dvd_finset_prod hp_star
    (dvd_trans ⟨α i₀, by rw [hα i₀, mul_comm]⟩ hp_dvd_β)
  have hstar_dvd_αj : star (α i₀) ∣ α j := hp_star.dvd_of_dvd_pow hj_dvd
  have hjeq : j = i₀ := by
    by_contra hne_j
    exact not_dvd_of_prime_norm_natAbs_ne
      (by rw [(Nz_lemma_conj (α i₀)).2, hnorm_i i₀]; exact (isIrregularElem_iff.mp (hp i₀)).1)
      (by rw [hnorm_i j]; exact (isIrregularElem_iff.mp (hp j)).1)
      (by rw [(Nz_lemma_conj (α i₀)).2, hnorm_i i₀, hnorm_i j]; intro heq
          exact hp_abs (Ne.symm hne_j) (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
      hstar_dvd_αj
  subst hjeq
  exact (not_dvd_star_of_not_isSpecialElem (hp j) (hns j) (hα j)).2 hstar_dvd_αj

/-- Positive primitive solution existence for products of non-special irregular prime powers
(`\label{theo_4_miniatur}`), repaired with the required positivity hypothesis
$0 < \prod_{l=1}^n p_l^{k_l}$ (see `counterexample_theo_4_miniatur_neg_M`). When $n \ge 1$, the
unit $\varepsilon$ is also unique. -/
theorem theo_4_miniatur {z : ℤ} {n : ℕ} {k : Fin n → ℕ} {p : Fin n → ℤ} {α : Fin n → ZRing z}
    (hz : 0 ≤ z) (hk : ∀ i, 1 ≤ k i)
    (hp : ∀ i, IsIrregularElem z (p i)) (hns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|))
    (hM_pos : 0 < ∏ i, p i ^ k i) :
    (∃ ε : (ZRing z)ˣ, IsPosPrimSolution z (∏ i, p i ^ k i) ((ε : ZRing z) * ∏ i, α i ^ k i)) ∧
    (1 ≤ n → ∃! ε : (ZRing z)ˣ,
      IsPosPrimSolution z (∏ i, p i ^ k i) ((ε : ZRing z) * ∏ i, α i ^ k i)) := by
  have hprim := theo_4_miniatur_prim k hp hns hα hp_abs
  have hsol : IsDiophantineSolution z (∏ i, p i ^ k i) (∏ i, α i ^ k i) :=
    isDiophantineSolution_iff.mpr (isPrimSolution_iff.mp hprim).1
  obtain ⟨_, ⟨ε₀, hε₀⟩, huniq_imp⟩ := (coro_pos_sol hz hM_pos).2 (∏ i, α i ^ k i) hsol
  have hε₀_pp : IsPosPrimSolution z (∏ i, p i ^ k i) ((ε₀ : ZRing z) * ∏ i, α i ^ k i) :=
    isPosPrimSolution_iff_pos_and_prim.mpr
      ⟨hε₀, isPrimSolution_unit_mul_of_norm_eq hprim (isPosSolution_iff.mp hε₀).1⟩
  refine ⟨⟨ε₀, hε₀_pp⟩, fun hn ↦ ?_⟩
  have hM_gt1 : 1 < ∏ i, p i ^ k i := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hnat_ge : ∀ i : Fin n, 1 ≤ (p i ^ k i).natAbs := fun i ↦ by
      rw [Int.natAbs_pow]
      exact Nat.one_le_pow _ _ (Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (hp i)).1).pos
    have hnat0 : 2 ≤ (p ⟨0, hn⟩ ^ k ⟨0, hn⟩).natAbs := by
      rw [Int.natAbs_pow]
      have hge2 := (Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (hp ⟨0, hn⟩)).1).two_le
      calc 2 = 2 ^ 1 := by simp
        _ ≤ (p ⟨0, hn⟩).natAbs ^ 1 := Nat.pow_le_pow_left hge2 1
        _ ≤ (p ⟨0, hn⟩).natAbs ^ k ⟨0, hn⟩ := Nat.pow_le_pow_right (by omega) (hk ⟨0, hn⟩)
    have hprod_nat : (∏ i, p i ^ k i).natAbs = ∏ i, (p i ^ k i).natAbs := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    have hge2 : 2 ≤ (∏ i, p i ^ k i).natAbs := by
      rw [hprod_nat, ← Finset.mul_prod_erase Finset.univ _ h0]
      have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i ^ k i).natAbs :=
        Finset.one_le_prod fun i _ ↦ hnat_ge i
      nlinarith
    omega
  obtain ⟨ε₁, hε₁, hε₁_uniq⟩ := huniq_imp (not_associated_pos_nat_of_isPrimSolution hM_gt1 hprim)
  exact ⟨ε₁,
    isPosPrimSolution_iff_pos_and_prim.mpr
      ⟨hε₁, isPrimSolution_unit_mul_of_norm_eq hprim (isPosSolution_iff.mp hε₁).1⟩,
    fun ε hε ↦ hε₁_uniq ε (isPosPrimSolution_iff_pos_and_prim.mp hε).1⟩

/-- Counterexample showing that positive-solution existence for products of non-special irregular
prime powers requires the positivity condition $0 < \prod_l p_l^{k_l}$: for $z = 6$, $n = 1$,
$k_1 = 1$, $p_1 = -7$, and $\alpha_1 = 4 - i_6$, all other hypotheses of `theo_4_miniatur` hold,
yet $M = -7 < 0$ admits no positive solution to $x^2 + 6xy + y^2 = -7$. -/
theorem counterexample_theo_4_miniatur_neg_M :
    let z : ℤ := 6
    let k : Fin 1 → ℕ := fun _ ↦ 1
    let p : Fin 1 → ℤ := fun _ ↦ -7
    let α : Fin 1 → ZRing z := fun _ ↦ ⟨4, -1⟩
    0 ≤ z ∧ (∀ i, 1 ≤ k i) ∧ (∀ i, IsIrregularElem z (p i)) ∧
    (∀ i, ¬IsSpecialElem z (p i)) ∧ (∀ i, (p i : ZRing z) = α i * star (α i)) ∧
    Pairwise (fun i j ↦ |p i| ≠ |p j|) ∧
    ¬∃ β : ZRing z, IsPosSolution z (∏ i, p i ^ k i) β := by
  dsimp only
  refine ⟨by decide, fun _ ↦ le_rfl, fun _ ↦ example_pos_sol_49.1,
    fun _ ↦ example_pos_sol_49.2.1, fun _ ↦ example_pos_sol_49.2.2.1,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
  rintro ⟨β, hβ⟩
  obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hβ
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, pow_one] at hnorm
  rw [zRing_norm_eq] at hnorm
  nlinarith [sq_nonneg β.re, sq_nonneg β.im, mul_nonneg hre him]

/-! ### Section 5.1: Main Theorem (`theo_main`) -/

/-- Exact evaluation of $\lceil 2^{n - 1} \rceil$ for $n \in \mathbb{N}$: it equals $2^{n - 1}$
(which is $1$ at $n = 0$ and $2^{n-1}$ for $n \ge 1$). -/
theorem nat_ceil_two_zpow_sub_one (n : ℕ) :
    Nat.ceil ((2 : ℚ) ^ ((n : ℤ) - 1)) = 2 ^ (n - 1) := by
  cases n with
  | zero =>
    change Nat.ceil ((2 : ℚ) ^ (-1 : ℤ)) = 1
    rw [zpow_neg_one, Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)]
    norm_num
  | succ m =>
    have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast, show (2 : ℚ) ^ m = ((2 ^ m : ℕ) : ℚ) by push_cast; rfl,
      Nat.ceil_natCast, Nat.add_sub_cancel]

/-- Regular prime divisor obstruction in a UFD (`\label{theo_main}`, Part 3): if `ZRing z` is a
unique factorization domain and a regular prime $p$ divides $M$, then $x^2 + zxy + y^2 = M$ has no
primitive solution in `ZRing z`. -/
theorem not_isPrimSolution_of_isRegularElem_dvd {z p M : ℤ}
    (hUFD : UniqueFactorizationMonoid (ZRing z)) (hp : IsRegularElem z p) (hdvd : p ∣ M) :
    (∀ γ : ZRing z, ¬IsPrimSolution z M γ) ∧ posPrimSolPairs z M = ∅ := by
  have : UniqueFactorizationMonoid (ZRing z) := hUFD
  obtain ⟨hp_prime, hp_irr⟩ := isRegularElem_iff.mp hp
  have hp_zprime : Prime (p : ZRing z) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hno : ∀ γ : ZRing z, ¬IsPrimSolution z M γ := by
    intro γ hγ
    obtain ⟨hnorm, hcop⟩ := isPrimSolution_iff.mp hγ
    have hdvd_prod : (p : ZRing z) ∣ γ * star γ := by
      rw [← intCast_eq_mul_star_iff.mpr hnorm]
      exact map_dvd (Int.castRingHom (ZRing z)) hdvd
    have hdvd_γ : (p : ZRing z) ∣ γ := by
      rcases hp_zprime.dvd_or_dvd hdvd_prod with h1 | ⟨ξ, hξ⟩
      · exact h1
      · refine ⟨star ξ, ?_⟩
        calc γ = star (star γ) := (star_star γ).symm
          _ = star ((p : ZRing z) * ξ) := by rw [hξ]
          _ = (p : ZRing z) * star ξ := by rw [star_mul', star_intCast_zRing]
    obtain ⟨hre, him⟩ := (lem_trinity_divisability.2.2 p γ).mp hdvd_γ
    exact hp_prime.not_isUnit (hcop.isUnit_of_dvd' hre him)
  refine ⟨hno, ?_⟩
  ext s
  simp only [mem_posPrimSolPairs_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨γ, hγ, _⟩
  exact hno γ (isPosPrimSolution_iff_pos_and_prim.mp hγ).2

private theorem card_finset_mem_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun I : Finset (Fin n) ↦ (⟨0, hn⟩ : Fin n) ∈ I)).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun I : Finset (Fin n) ↦ i₀ ∈ I)
  let T : Finset (Finset (Fin n)) := (Finset.univ.erase i₀).powerset
  have hcard_eq : S.card = T.card := by
    refine Finset.card_bij (fun I _ ↦ I.erase i₀) ?_ ?_ ?_
    · intro I _
      simp only [T, Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · intro I₁ hI₁ I₂ hI₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hI₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hI₂).2, heq]
    · intro J hJ
      have hnot : i₀ ∉ J := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ h)).1 rfl
      refine ⟨insert i₀ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert hnot⟩
  rw [hcard_eq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

private theorem special_factor_exists {z q : ℤ} {r : ℕ} (hr : r ∈ ({0, 1} : Set ℕ))
    (hq : q = 1 ∨ IsSpecialElem z q) :
    ∃ β : ZRing z, β.norm = q ^ r ∧ Associated β (star β) ∧
      (r = 1 ∧ q ≠ 1 → Prime β ∧ (q : ZRing z) = β * star β) ∧
      (¬(r = 1 ∧ q ≠ 1) → β = 1) := by
  by_cases hact : r = 1 ∧ q ≠ 1
  · obtain ⟨rfl, hne⟩ := hact
    have hspec : IsSpecialElem z q := hq.resolve_left hne
    obtain ⟨hirr, β, hβ_mul, hassoc⟩ := isSpecialElem_iff.mp hspec
    refine ⟨β, by rw [pow_one]; exact intCast_eq_mul_star_iff.mp hβ_mul, hassoc,
      fun _ ↦ ⟨(prime_of_isIrregularElem_of_mul_star hirr hβ_mul).1, hβ_mul⟩,
      fun hnot ↦ absurd ⟨rfl, hne⟩ hnot⟩
  · refine ⟨1, ?_, by rw [star_one], fun h ↦ absurd h hact, fun _ ↦ rfl⟩
    simp only [QuadraticAlgebra.norm_one]
    rcases hr with rfl | rfl
    · simp
    · have hq1 : q = 1 := by tauto
      simp [hq1]

private theorem prime_norm_eq_not_dvd_special {z q p : ℤ} {r : ℕ} {α β π : ZRing z}
    (hβ_act : r = 1 ∧ q ≠ 1 → Prime β ∧ (q : ZRing z) = β * star β)
    (hβ_inact : ¬(r = 1 ∧ q ≠ 1) → β = 1)
    (hq : q = 1 ∨ IsSpecialElem z q)
    (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p) (hα : (p : ZRing z) = α * star α)
    (hπ : Prime π) (hπn : π.norm = p) : ¬(π ∣ β) := by
  intro hdiv
  by_cases ha : r = 1 ∧ q ≠ 1
  · have hspec : IsSpecialElem z q := hq.resolve_left ha.2
    have hβ_norm : β.norm = q := intCast_eq_mul_star_iff.mp (hβ_act ha).2
    exact not_dvd_of_prime_norm_natAbs_ne
      (hπn ▸ (isIrregularElem_iff.mp hp).1)
      (hβ_norm ▸ (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec).1).1)
      (by rw [hπn, hβ_norm]; intro heq
          exact abs_special_ne_abs_nonSpecial hspec hp hns hα
            (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
      hdiv
  · rw [hβ_inact ha] at hdiv
    exact hπ.not_isUnit (isUnit_of_dvd_one hdiv)

private theorem prime_dvd_alphaI_dichotomy {z : ℤ} {n : ℕ} {q₁ q₂ : ℤ} {r₁ r₂ : ℕ}
    {p : Fin n → ℤ} {k : Fin n → ℕ} {α : Fin n → ZRing z} {β₁ β₂ : ZRing z}
    (hp_irr : ∀ i, IsIrregularElem z (p i)) (hp_ns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|))
    (hq₁ : q₁ = 1 ∨ IsSpecialElem z q₁) (hq₂ : q₂ = 1 ∨ IsSpecialElem z q₂)
    (hβ₁_act : r₁ = 1 ∧ q₁ ≠ 1 → Prime β₁ ∧ (q₁ : ZRing z) = β₁ * star β₁)
    (hβ₁_inact : ¬(r₁ = 1 ∧ q₁ ≠ 1) → β₁ = 1)
    (hβ₂_act : r₂ = 1 ∧ q₂ ≠ 1 → Prime β₂ ∧ (q₂ : ZRing z) = β₂ * star β₂)
    (hβ₂_inact : ¬(r₂ = 1 ∧ q₂ ≠ 1) → β₂ = 1)
    {I : Finset (Fin n)} {i₀ : Fin n} {π : ZRing z}
    (hπ : Prime π) (hπn : π.norm = p i₀)
    (hdiv : π ∣ β₁ * β₂ * (∏ i ∈ I, α i ^ k i) *
      (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) :
    (i₀ ∈ I ∧ π ∣ α i₀) ∨ (i₀ ∉ I ∧ π ∣ star (α i₀)) := by
  classical
  have hnorm_αi : ∀ i : Fin n, (α i).norm = p i := fun i ↦ intCast_eq_mul_star_iff.mp (hα i)
  have hnorm_star_αi : ∀ i : Fin n, (star (α i)).norm = p i := fun i ↦ by
    rw [(Nz_lemma_conj (α i)).2, hnorm_αi i]
  have hnot1 : ¬(π ∣ β₁) :=
    prime_norm_eq_not_dvd_special hβ₁_act hβ₁_inact hq₁ (hp_irr i₀) (hp_ns i₀) (hα i₀) hπ hπn
  have hnot2 : ¬(π ∣ β₂) :=
    prime_norm_eq_not_dvd_special hβ₂_act hβ₂_inact hq₂ (hp_irr i₀) (hp_ns i₀) (hα i₀) hπ hπn
  have hdiv' : π ∣ (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i) := by
    have h1 : π ∣ (β₁ * β₂) *
        ((∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) := by
      convert hdiv using 1; ring
    exact (hπ.dvd_or_dvd h1).resolve_left fun h12 ↦ (hπ.dvd_or_dvd h12).elim hnot1 hnot2
  rcases hπ.dvd_or_dvd hdiv' with hL | hR
  · obtain ⟨j, hjI, hjd⟩ := prime_dvd_finset_prod hπ hL
    have hπ_αj : π ∣ α j := hπ.dvd_of_dvd_pow hjd
    have hjeq : j = i₀ := by
      by_contra hne_j
      exact not_dvd_of_prime_norm_natAbs_ne
        (hπn ▸ (isIrregularElem_iff.mp (hp_irr i₀)).1)
        (hnorm_αi j ▸ (isIrregularElem_iff.mp (hp_irr j)).1)
        (by rw [hπn, hnorm_αi j]; intro heq
            exact hp_abs (Ne.symm hne_j) (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
        hπ_αj
    subst hjeq; exact Or.inl ⟨hjI, hπ_αj⟩
  · obtain ⟨j, hjC, hjd⟩ := prime_dvd_finset_prod hπ hR
    have hπ_sαj : π ∣ star (α j) := hπ.dvd_of_dvd_pow hjd
    have hjeq : j = i₀ := by
      by_contra hne_j
      exact not_dvd_of_prime_norm_natAbs_ne
        (hπn ▸ (isIrregularElem_iff.mp (hp_irr i₀)).1)
        (hnorm_star_αi j ▸ (isIrregularElem_iff.mp (hp_irr j)).1)
        (by rw [hπn, hnorm_star_αi j]; intro heq
            exact hp_abs (Ne.symm hne_j) (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
        hπ_sαj
    subst hjeq; exact Or.inr ⟨(Finset.mem_sdiff.mp hjC).2, hπ_sαj⟩

private theorem not_sq_dvd_special_part {z : ℤ} {n : ℕ} {q₁ q₂ : ℤ} {r₁ r₂ : ℕ}
    {p : Fin n → ℤ} {k : Fin n → ℕ} {α : Fin n → ZRing z} {g : ℕ}
    (hr₁ : r₁ ∈ ({0, 1} : Set ℕ)) (hr₂ : r₂ ∈ ({0, 1} : Set ℕ))
    (hp_irr : ∀ i, IsIrregularElem z (p i)) (hp_ns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hq₁ : q₁ = 1 ∨ IsSpecialElem z q₁) (hq₂ : q₂ = 1 ∨ IsSpecialElem z q₂)
    (hq_abs : q₁ ≠ 1 → q₂ ≠ 1 → |q₁| ≠ |q₂|)
    (hg_prime : Nat.Prime g)
    (hg_dvd : (g : ℤ) ∣ q₁ ^ r₁)
    (hg_sq : (g : ℤ) ^ 2 ∣ q₁ ^ r₁ * q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i) : False := by
  have hg_int : Prime (g : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hg_prime)
  have hr1 : r₁ = 1 := by
    rcases hr₁ with rfl | rfl
    · rw [pow_zero] at hg_dvd; exact absurd (isUnit_of_dvd_one hg_dvd) hg_int.not_isUnit
    · rfl
  subst hr1; rw [pow_one] at hg_dvd hg_sq
  have hq1_ne1 : q₁ ≠ 1 := fun h1 ↦ hg_int.not_isUnit (isUnit_of_dvd_one (h1 ▸ hg_dvd))
  have hspec1 : IsSpecialElem z q₁ := hq₁.resolve_left hq1_ne1
  have hq1_nat : Nat.Prime q₁.natAbs :=
    Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec1).1).1
  have hg_eq : g = q₁.natAbs :=
    (Nat.dvd_prime hq1_nat).mp (by simpa using Int.natAbs_dvd_natAbs.mpr hg_dvd)
      |>.resolve_left hg_prime.ne_one
  subst hg_eq
  have hdvd_rest : (q₁.natAbs : ℤ) ∣ q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i := by
    have h1 : (q₁.natAbs : ℤ) ^ 2 ∣ q₁ * (q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i) := by
      simpa [mul_assoc] using hg_sq
    have h2 : q₁.natAbs * q₁.natAbs ∣ q₁.natAbs * (q₂ ^ r₂ * ∏ i, p i ^ k i).natAbs := by
      simpa [sq, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h1
    have h3 : q₁.natAbs ∣ (q₂ ^ r₂ * ∏ i, p i ^ k i).natAbs :=
      (mul_dvd_mul_iff_left hq1_nat.ne_zero).mp h2
    exact Int.natAbs_dvd.mp (by simpa using h3)
  rcases hg_int.dvd_or_dvd hdvd_rest with hd_q2 | hd_prod
  · have hr2 : r₂ = 1 := by
      rcases hr₂ with rfl | rfl
      · rw [pow_zero] at hd_q2; exact absurd (isUnit_of_dvd_one hd_q2) hg_int.not_isUnit
      · rfl
    subst hr2; rw [pow_one] at hd_q2
    have hq2_ne1 : q₂ ≠ 1 := fun h1 ↦ hg_int.not_isUnit (isUnit_of_dvd_one (h1 ▸ hd_q2))
    have hspec2 : IsSpecialElem z q₂ := hq₂.resolve_left hq2_ne1
    have hq2_nat : Nat.Prime q₂.natAbs :=
      Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec2).1).1
    have heq : q₁.natAbs = q₂.natAbs :=
      (Nat.dvd_prime hq2_nat).mp (by simpa using Int.natAbs_dvd_natAbs.mpr hd_q2)
        |>.resolve_left hq1_nat.ne_one
    exact hq_abs hq1_ne1 hq2_ne1 (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq])
  · obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod hg_int hd_prod
    have hpi_nat : Nat.Prime (p i).natAbs :=
      Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (hp_irr i)).1
    have heq : q₁.natAbs = (p i).natAbs :=
      (Nat.dvd_prime hpi_nat).mp
        (by simpa using Int.natAbs_dvd_natAbs.mpr (hg_int.dvd_of_dvd_pow hi))
        |>.resolve_left hq1_nat.ne_one
    exact abs_special_ne_abs_nonSpecial hspec1 (hp_irr i) (hp_ns i) (hα i)
      (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq])

private theorem alphaI_isPrimSolution {z : ℤ} {n : ℕ} {M q₁ q₂ : ℤ} {r₁ r₂ : ℕ}
    {p : Fin n → ℤ} {k : Fin n → ℕ} {α : Fin n → ZRing z} {β₁ β₂ : ZRing z}
    (hM_eq : M = q₁ ^ r₁ * q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i)
    (hr₁ : r₁ ∈ ({0, 1} : Set ℕ)) (hr₂ : r₂ ∈ ({0, 1} : Set ℕ))
    (hp_irr : ∀ i, IsIrregularElem z (p i)) (hp_ns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|))
    (hq₁ : q₁ = 1 ∨ IsSpecialElem z q₁) (hq₂ : q₂ = 1 ∨ IsSpecialElem z q₂)
    (hq_abs : q₁ ≠ 1 → q₂ ≠ 1 → |q₁| ≠ |q₂|)
    (hβ₁_norm : β₁.norm = q₁ ^ r₁)
    (hβ₁_act : r₁ = 1 ∧ q₁ ≠ 1 → Prime β₁ ∧ (q₁ : ZRing z) = β₁ * star β₁)
    (hβ₁_inact : ¬(r₁ = 1 ∧ q₁ ≠ 1) → β₁ = 1)
    (hβ₂_norm : β₂.norm = q₂ ^ r₂)
    (hβ₂_act : r₂ = 1 ∧ q₂ ≠ 1 → Prime β₂ ∧ (q₂ : ZRing z) = β₂ * star β₂)
    (hβ₂_inact : ¬(r₂ = 1 ∧ q₂ ≠ 1) → β₂ = 1)
    (I : Finset (Fin n)) :
    IsPrimSolution z M
      (β₁ * β₂ * (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) := by
  classical
  let αI := β₁ * β₂ * (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)
  have hnorm_αi : ∀ i : Fin n, (α i).norm = p i := fun i ↦ intCast_eq_mul_star_iff.mp (hα i)
  have hnorm_star_αi : ∀ i : Fin n, (star (α i)).norm = p i := fun i ↦ by
    rw [(Nz_lemma_conj (α i)).2, hnorm_αi i]
  have hαI_norm : αI.norm = M := by
    dsimp only [αI]
    rw [Nz_lemma_mul, Nz_lemma_mul, Nz_lemma_mul, hβ₁_norm, hβ₂_norm,
      norm_finset_prod_zRing, norm_finset_prod_zRing]
    have h1 : ∏ i ∈ I, (α i ^ k i).norm = ∏ i ∈ I, p i ^ k i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow_zRing, hnorm_αi i]
    have h2 : ∏ i ∈ Finset.univ \ I, ((star (α i)) ^ k i).norm =
        ∏ i ∈ Finset.univ \ I, p i ^ k i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow_zRing, hnorm_star_αi i]
    rw [h1, h2, mul_assoc (q₁ ^ r₁ * q₂ ^ r₂), mul_comm (∏ i ∈ I, p i ^ k i),
      Finset.prod_sdiff (Finset.subset_univ I), ← hM_eq]
  refine isPrimSolution_iff.mpr ⟨hαI_norm, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  let g : ℕ := Int.gcd αI.re αI.im
  have hq_prime : Nat.Prime g.minFac := Nat.minFac_prime hne
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_re : (g.minFac : ℤ) ∣ αI.re :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_left _ _)
  have hq_dvd_im : (g.minFac : ℤ) ∣ αI.im :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_g) (Int.gcd_dvd_right _ _)
  have hq2_dvd_M : (g.minFac : ℤ) ^ 2 ∣ M := by
    have := lem_trinity_divisability.2.1 (g.minFac : ℤ) αI ⟨hq_dvd_re, hq_dvd_im⟩
    rwa [hαI_norm] at this
  have hq_dvd_M : (g.minFac : ℤ) ∣ M := dvd_trans (dvd_pow_self _ (by decide)) hq2_dvd_M
  have hq_int_prime : Prime (g.minFac : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)
  rw [hM_eq] at hq_dvd_M hq2_dvd_M
  rcases hq_int_prime.dvd_or_dvd hq_dvd_M with hq_dvd_q12 | hq_dvd_prod
  · rcases hq_int_prime.dvd_or_dvd hq_dvd_q12 with hd1 | hd2
    · exact not_sq_dvd_special_part hr₁ hr₂ hp_irr hp_ns hα hq₁ hq₂ hq_abs hq_prime hd1 hq2_dvd_M
    · exact not_sq_dvd_special_part hr₂ hr₁ hp_irr hp_ns hα hq₂ hq₁
        (fun h2 h1 ↦ (hq_abs h1 h2).symm) hq_prime hd2 (by convert hq2_dvd_M using 1; ring)
  · obtain ⟨i₀, _, hi₀_dvd⟩ := prime_dvd_finset_prod hq_int_prime hq_dvd_prod
    have hpi₀_nat : Nat.Prime (p i₀).natAbs :=
      Int.prime_iff_natAbs_prime.mp (isIrregularElem_iff.mp (hp_irr i₀)).1
    have hq_eq : g.minFac = (p i₀).natAbs :=
      (Nat.dvd_prime hpi₀_nat).mp
        (by simpa using Int.natAbs_dvd_natAbs.mpr (hq_int_prime.dvd_of_dvd_pow hi₀_dvd))
        |>.resolve_left hq_prime.ne_one
    have hp_dvd_αI : (p i₀ : ZRing z) ∣ αI := by
      refine (lem_trinity_divisability.2.2 (p i₀) αI).mpr ⟨?_, ?_⟩
      · rw [← Int.natAbs_dvd, ← hq_eq]; exact hq_dvd_re
      · rw [← Int.natAbs_dvd, ← hq_eq]; exact hq_dvd_im
    obtain ⟨hpα, hpαs⟩ := prime_of_isIrregularElem_of_mul_star (hp_irr i₀) (hα i₀)
    by_cases hi₀I : i₀ ∈ I
    · rcases prime_dvd_alphaI_dichotomy hp_irr hp_ns hα hp_abs hq₁ hq₂
          hβ₁_act hβ₁_inact hβ₂_act hβ₂_inact hpαs (hnorm_star_αi i₀)
          (dvd_trans ⟨α i₀, by rw [hα i₀, mul_comm]⟩ hp_dvd_αI) with ⟨_, hd⟩ | ⟨hnot, _⟩
      · exact (not_dvd_star_of_not_isSpecialElem (hp_irr i₀) (hp_ns i₀) (hα i₀)).2 hd
      · exact hnot hi₀I
    · rcases prime_dvd_alphaI_dichotomy hp_irr hp_ns hα hp_abs hq₁ hq₂
          hβ₁_act hβ₁_inact hβ₂_act hβ₂_inact hpα (hnorm_αi i₀)
          (dvd_trans ⟨star (α i₀), hα i₀⟩ hp_dvd_αI) with ⟨hin, _⟩ | ⟨_, hd⟩
      · exact hi₀I hin
      · exact (not_dvd_star_of_not_isSpecialElem (hp_irr i₀) (hp_ns i₀) (hα i₀)).1 hd

private theorem alphaI_dvd_of_isPosPrimSolution {z : ℤ} {n : ℕ} {M q₁ q₂ : ℤ} {r₁ r₂ : ℕ}
    {p : Fin n → ℤ} {k : Fin n → ℕ} {α : Fin n → ZRing z} {β₁ β₂ γ : ZRing z}
    (hdom : IsDomain (ZRing z))
    (hM_eq : M = q₁ ^ r₁ * q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i)
    (hk : ∀ i, 1 ≤ k i)
    (hp_irr : ∀ i, IsIrregularElem z (p i)) (hp_ns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|))
    (hq₁ : q₁ = 1 ∨ IsSpecialElem z q₁) (hq₂ : q₂ = 1 ∨ IsSpecialElem z q₂)
    (hq_abs : q₁ ≠ 1 → q₂ ≠ 1 → |q₁| ≠ |q₂|)
    (hβ₁_assoc : Associated β₁ (star β₁))
    (hβ₁_act : r₁ = 1 ∧ q₁ ≠ 1 → Prime β₁ ∧ (q₁ : ZRing z) = β₁ * star β₁)
    (hβ₁_inact : ¬(r₁ = 1 ∧ q₁ ≠ 1) → β₁ = 1)
    (hβ₂_assoc : Associated β₂ (star β₂))
    (hβ₂_act : r₂ = 1 ∧ q₂ ≠ 1 → Prime β₂ ∧ (q₂ : ZRing z) = β₂ * star β₂)
    (hβ₂_inact : ¬(r₂ = 1 ∧ q₂ ≠ 1) → β₂ = 1)
    (hγ : IsPosPrimSolution z M γ) :
    ∃ I : Finset (Fin n),
      (β₁ * β₂ * (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) ∣ γ := by
  classical
  have := hdom
  obtain ⟨hγ_norm, _, _, hγ_cop⟩ := isPosPrimSolution_iff.mp hγ
  have hγ_prod : γ * star γ = (M : ZRing z) := (intCast_eq_mul_star_iff.mpr hγ_norm).symm
  have hnorm_αi : ∀ i : Fin n, (α i).norm = p i := fun i ↦ intCast_eq_mul_star_iff.mp (hα i)
  have hnorm_star_αi : ∀ i : Fin n, (star (α i)).norm = p i := fun i ↦ by
    rw [(Nz_lemma_conj (α i)).2, hnorm_αi i]
  have hpα_prime : ∀ i : Fin n, Prime (α i) ∧ Prime (star (α i)) := fun i ↦
    prime_of_isIrregularElem_of_mul_star (hp_irr i) (hα i)
  have hβ_dvd_γ : ∀ (q : ℤ) (r : ℕ) (β : ZRing z), Associated β (star β) →
      (r = 1 ∧ q ≠ 1 → Prime β ∧ (q : ZRing z) = β * star β) →
      (¬(r = 1 ∧ q ≠ 1) → β = 1) → (q ^ r : ℤ) ∣ M → β ∣ γ := by
    intro q r β hassoc hact hinact hqdvd
    by_cases ha : r = 1 ∧ q ≠ 1
    · obtain ⟨hβ_prime, hβ_mul⟩ := hact ha
      have hqM : (q : ZRing z) ∣ γ * star γ := by
        rw [hγ_prod]
        exact map_dvd (Int.castRingHom (ZRing z)) (by rwa [ha.1, pow_one] at hqdvd)
      rcases hβ_prime.dvd_or_dvd (dvd_trans ⟨star β, hβ_mul⟩ hqM) with h1 | ⟨ξ, hξ⟩
      · exact h1
      · obtain ⟨u, hu⟩ := hassoc
        exact ⟨(u : ZRing z) * star ξ, by
          calc γ = star (star γ) := (star_star γ).symm
            _ = star (β * ξ) := by rw [hξ]
            _ = star β * star ξ := star_mul' β ξ
            _ = β * ((u : ZRing z) * star ξ) := by rw [← hu, mul_assoc]⟩
    · rw [hinact ha]; exact one_dvd γ
  have hβ₁_dvd : β₁ ∣ γ := hβ_dvd_γ q₁ r₁ β₁ hβ₁_assoc hβ₁_act hβ₁_inact
    ⟨q₂ ^ r₂ * ∏ i, p i ^ k i, by rw [hM_eq]; ring⟩
  have hβ₂_dvd : β₂ ∣ γ := hβ_dvd_γ q₂ r₂ β₂ hβ₂_assoc hβ₂_act hβ₂_inact
    ⟨q₁ ^ r₁ * ∏ i, p i ^ k i, by rw [hM_eq]; ring⟩
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ α i ∣ γ)
  have hi_dvd : ∀ i : Fin n, (if i ∈ I then α i else star (α i)) ^ k i ∣ γ := by
    intro i
    have hpik_dvd : (p i : ZRing z) ^ k i ∣ γ * star γ := by
      rw [hγ_prod, ← Int.cast_pow]
      exact map_dvd (Int.castRingHom (ZRing z))
        (hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    rcases dvd_or_star_dvd_pow (hp_irr i) (hp_ns i) (hα i) hγ_cop (k i) hpik_dvd with h1 | h2
    · have hiI : i ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, dvd_trans (dvd_pow_self (α i) (by have := hk i; omega)) h1⟩
      simpa [hiI] using h1
    · by_cases hiI : i ∈ I
      · exfalso
        obtain ⟨γ₁, hγ₁⟩ := (Finset.mem_filter.mp hiI).2
        have hsαi_dvd : star (α i) ∣ α i * γ₁ := by
          rw [← hγ₁]; exact dvd_trans (dvd_pow_self (star (α i)) (by have := hk i; omega)) h2
        obtain ⟨γ₂, rfl⟩ := ((hpα_prime i).2.dvd_or_dvd hsαi_dvd).resolve_left
          (not_dvd_star_of_not_isSpecialElem (hp_irr i) (hp_ns i) (hα i)).2
        obtain ⟨hre, him⟩ := (lem_trinity_divisability.2.2 (p i) γ).mp
          ⟨γ₂, by rw [hγ₁, hα i]; ring⟩
        exact (isIrregularElem_iff.mp (hp_irr i)).1.not_isUnit (hγ_cop.isUnit_of_dvd' hre him)
      · simpa [hiI] using h2
  have hprod_I_dvd :
      ((∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) ∣ γ := by
    have h1 : (∏ i : Fin n, (if i ∈ I then α i else star (α i)) ^ k i) ∣ γ := by
      refine prime_pow_finset_prod_dvd
        (fun i _ ↦ by split_ifs; exacts [(hpα_prime i).1, (hpα_prime i).2])
        (fun i _ j _ hij ↦ not_associated_of_norm_natAbs_ne ?_) (fun i _ ↦ hi_dvd i)
      have hni : (if i ∈ I then α i else star (α i)).norm = p i := by
        split_ifs; exacts [hnorm_αi i, hnorm_star_αi i]
      have hnj : (if j ∈ I then α j else star (α j)).norm = p j := by
        split_ifs; exacts [hnorm_αi j, hnorm_star_αi j]
      rw [hni, hnj]; intro heq
      exact hp_abs hij (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq])
    have hsplit : (∏ i : Fin n, (if i ∈ I then α i else star (α i)) ^ k i) =
        (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i) := by
      rw [mul_comm, ← Finset.prod_sdiff (Finset.subset_univ I)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rwa [hsplit] at h1
  have hnot_β_dvd_Iprod : ∀ (q : ℤ) (r : ℕ) (β : ZRing z),
      (r = 1 ∧ q ≠ 1 → Prime β ∧ (q : ZRing z) = β * star β) →
      (q = 1 ∨ IsSpecialElem z q) → r = 1 ∧ q ≠ 1 →
      ¬(β ∣ (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)) := by
    intro q r β hact hq ha hd
    obtain ⟨hβp, hβ_mul⟩ := hact ha
    have hspec := hq.resolve_left ha.2
    have hβ_norm : β.norm = q := intCast_eq_mul_star_iff.mp hβ_mul
    rcases hβp.dvd_or_dvd hd with hL | hR
    · obtain ⟨j, _, hjd⟩ := prime_dvd_finset_prod hβp hL
      exact not_dvd_of_prime_norm_natAbs_ne
        (hβ_norm ▸ (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec).1).1)
        (hnorm_αi j ▸ (isIrregularElem_iff.mp (hp_irr j)).1)
        (by rw [hβ_norm, hnorm_αi j]; intro heq
            exact abs_special_ne_abs_nonSpecial hspec (hp_irr j) (hp_ns j) (hα j)
              (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
        (hβp.dvd_of_dvd_pow hjd)
    · obtain ⟨j, _, hjd⟩ := prime_dvd_finset_prod hβp hR
      exact not_dvd_of_prime_norm_natAbs_ne
        (hβ_norm ▸ (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec).1).1)
        (hnorm_star_αi j ▸ (isIrregularElem_iff.mp (hp_irr j)).1)
        (by rw [hβ_norm, hnorm_star_αi j]; intro heq
            exact abs_special_ne_abs_nonSpecial hspec (hp_irr j) (hp_ns j) (hα j)
              (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
        (hβp.dvd_of_dvd_pow hjd)
  obtain ⟨γ₁, hγ₁⟩ := hprod_I_dvd
  have hβ₂_dvd_γ₁ : β₂ ∣ γ₁ := by
    by_cases ha2 : r₂ = 1 ∧ q₂ ≠ 1
    · rw [hγ₁] at hβ₂_dvd
      exact ((hβ₂_act ha2).1.dvd_or_dvd hβ₂_dvd).resolve_left
        (hnot_β_dvd_Iprod q₂ r₂ β₂ hβ₂_act hq₂ ha2)
    · rw [hβ₂_inact ha2]; exact one_dvd γ₁
  obtain ⟨γ₂, rfl⟩ := hβ₂_dvd_γ₁
  have hβ₁_dvd_γ₂ : β₁ ∣ γ₂ := by
    by_cases ha1 : r₁ = 1 ∧ q₁ ≠ 1
    · rw [hγ₁] at hβ₁_dvd
      have hβ₁_dvd' : β₁ ∣ β₂ * γ₂ := ((hβ₁_act ha1).1.dvd_or_dvd hβ₁_dvd).resolve_left
        (hnot_β_dvd_Iprod q₁ r₁ β₁ hβ₁_act hq₁ ha1)
      by_cases ha2 : r₂ = 1 ∧ q₂ ≠ 1
      · refine ((hβ₁_act ha1).1.dvd_or_dvd hβ₁_dvd').resolve_left ?_
        have h1n : β₁.norm = q₁ := intCast_eq_mul_star_iff.mp (hβ₁_act ha1).2
        have h2n : β₂.norm = q₂ := intCast_eq_mul_star_iff.mp (hβ₂_act ha2).2
        exact not_dvd_of_prime_norm_natAbs_ne
          (h1n ▸ (isIrregularElem_iff.mp (isSpecialElem_iff.mp (hq₁.resolve_left ha1.2)).1).1)
          (h2n ▸ (isIrregularElem_iff.mp (isSpecialElem_iff.mp (hq₂.resolve_left ha2.2)).1).1)
          (by rw [h1n, h2n]; intro heq
              exact hq_abs ha1.2 ha2.2 (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, heq]))
      · rwa [hβ₂_inact ha2, one_mul] at hβ₁_dvd'
    · rw [hβ₁_inact ha1]; exact one_dvd γ₂
  obtain ⟨γ₃, rfl⟩ := hβ₁_dvd_γ₂
  exact ⟨I, γ₃, by rw [hγ₁]; ring⟩

private theorem star_alphaI_associated {z : ℤ} {n : ℕ} {k : Fin n → ℕ}
    {α : Fin n → ZRing z} {β₁ β₂ : ZRing z}
    (hβ₁_assoc : Associated β₁ (star β₁)) (hβ₂_assoc : Associated β₂ (star β₂))
    (I : Finset (Fin n)) :
    Associated
      (star (β₁ * β₂ * (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)))
      (β₁ * β₂ * (∏ i ∈ Finset.univ \ I, α i ^ k i) *
        (∏ i ∈ Finset.univ \ (Finset.univ \ I), (star (α i)) ^ k i)) := by
  classical
  obtain ⟨u₁, hu₁⟩ := hβ₁_assoc
  obtain ⟨u₂, hu₂⟩ := hβ₂_assoc
  refine ⟨u₁⁻¹ * u₂⁻¹, ?_⟩
  have hcomp : Finset.univ \ (Finset.univ \ I) = I := by ext i; simp
  rw [hcomp, star_mul', star_mul', star_mul', star_finset_prod_zRing, star_finset_prod_zRing]
  have hprod1 : ∏ i ∈ I, star (α i ^ k i) = ∏ i ∈ I, (star (α i)) ^ k i :=
    Finset.prod_congr rfl fun i _ ↦ star_pow (α i) (k i)
  have hprod2 : ∏ i ∈ Finset.univ \ I, star ((star (α i)) ^ k i) =
      ∏ i ∈ Finset.univ \ I, α i ^ k i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [star_pow, star_star]
  rw [hprod1, hprod2, ← hu₁, ← hu₂, Units.val_mul]
  calc (β₁ * (u₁ : ZRing z)) * (β₂ * (u₂ : ZRing z)) *
          (∏ i ∈ I, (star (α i)) ^ k i) * (∏ i ∈ Finset.univ \ I, α i ^ k i) *
          (((u₁⁻¹ : (ZRing z)ˣ) : ZRing z) * ((u₂⁻¹ : (ZRing z)ˣ) : ZRing z))
      = β₁ * β₂ * (∏ i ∈ Finset.univ \ I, α i ^ k i) * (∏ i ∈ I, (star (α i)) ^ k i) *
          (((u₁ * u₁⁻¹ : (ZRing z)ˣ) : ZRing z) * ((u₂ * u₂⁻¹ : (ZRing z)ˣ) : ZRing z)) := by
        rw [Units.val_mul, Units.val_mul]; ring
    _ = β₁ * β₂ * (∏ i ∈ Finset.univ \ I, α i ^ k i) * (∏ i ∈ I, (star (α i)) ^ k i) := by
        simp

private theorem mirror_unit_associated_iff {z : ℤ} {x y : ZRing z} {εx εy : (ZRing z)ˣ} :
    (εy : ZRing z) * y = mirrorConj ((εx : ZRing z) * x) →
    Associated y (star x) := by
  intro hmir
  rw [lemma_mirror, star_mul'] at hmir
  let ustar : (ZRing z)ˣ := Units.map (starRingEnd (ZRing z)).toMonoidHom εx
  refine ⟨εy * (unitOmega z)⁻¹ * ustar⁻¹, ?_⟩
  have hinv1 : (ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) = 1 := by
    rw [← val_unitOmega, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv2 : star (εx : ZRing z) * (((ustar⁻¹ : (ZRing z)ˣ) : ZRing z)) = 1 := by
    change ((ustar : (ZRing z)ˣ) : ZRing z) * (((ustar⁻¹ : (ZRing z)ˣ) : ZRing z)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc y * (((εy * (unitOmega z)⁻¹ * ustar⁻¹ : (ZRing z)ˣ) : ZRing z))
      = ((εy : ZRing z) * y) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) *
          (((ustar⁻¹ : (ZRing z)ˣ) : ZRing z)) := by simp only [Units.val_mul]; ring
    _ = ((ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) *
          (star (εx : ZRing z) * (((ustar⁻¹ : (ZRing z)ˣ) : ZRing z))) * star x := by
        rw [hmir]; ring
    _ = star x := by rw [hinv1, hinv2, one_mul, one_mul]

private theorem mirror_unit_mul_of_associated_star {z : ℤ} {x y : ZRing z} (ε : (ZRing z)ˣ)
    (hass : Associated (star x) y) :
    ∃ v : (ZRing z)ˣ, mirrorConj ((ε : ZRing z) * x) = (v : ZRing z) * y := by
  obtain ⟨u, hu⟩ := hass
  let ustar : (ZRing z)ˣ := Units.map (starRingEnd (ZRing z)).toMonoidHom ε
  refine ⟨unitOmega z * ustar * u⁻¹, ?_⟩
  rw [lemma_mirror, star_mul', ← hu]
  dsimp only [ustar]; simp only [Units.val_mul, val_unitOmega]
  change (ω : ZRing z) * (star (ε : ZRing z) * star x) =
    (ω : ZRing z) * star (ε : ZRing z) * (((u⁻¹ : (ZRing z)ˣ) : ZRing z)) *
      (star x * (u : ZRing z))
  calc (ω : ZRing z) * (star (ε : ZRing z) * star x)
      = (ω : ZRing z) * star (ε : ZRing z) * star x *
          (((u⁻¹ * u : (ZRing z)ˣ) : ZRing z)) := by simp; ring
    _ = (ω : ZRing z) * star (ε : ZRing z) * (((u⁻¹ : (ZRing z)ˣ) : ZRing z)) *
          (star x * (u : ZRing z)) := by rw [Units.val_mul]; ring

/-- Exact counting part of the Main Theorem (`\label{theo_main}`, Part 1): for $z \ge 0$ and
$M = q_1^{r_1} q_2^{r_2} \prod_{i=1}^n p_i^{k_i} > 1$ with $r_1, r_2 \in \{0, 1\}$, $q_j \in \{1\}$
or special (with $|q_1| \ne |q_2|$ when both are special), and pairwise $|p_i|$-distinct
non-special irregular primes $p_i = \alpha_i \overline{\alpha_i}$ with $k_i \ge 1$, the number of
positive primitive solution pairs to $x^2 + zxy + y^2 = M$ is $\lceil 2^{n - 1} \rceil$. -/
theorem theo_main_count {z : ℤ} (hz : 0 ≤ z) (n : ℕ) {M q₁ q₂ : ℤ} {r₁ r₂ : ℕ}
    {p : Fin n → ℤ} {k : Fin n → ℕ} {α : Fin n → ZRing z}
    (hM_gt1 : 1 < M)
    (hM_eq : M = q₁ ^ r₁ * q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i)
    (hr₁ : r₁ ∈ ({0, 1} : Set ℕ)) (hr₂ : r₂ ∈ ({0, 1} : Set ℕ))
    (hk : ∀ i, 1 ≤ k i)
    (hp_irr : ∀ i, IsIrregularElem z (p i)) (hp_ns : ∀ i, ¬IsSpecialElem z (p i))
    (hα : ∀ i, (p i : ZRing z) = α i * star (α i))
    (hp_abs : Pairwise (fun i j ↦ |p i| ≠ |p j|))
    (hq₁ : q₁ = 1 ∨ IsSpecialElem z q₁) (hq₂ : q₂ = 1 ∨ IsSpecialElem z q₂)
    (hq_abs : q₁ ≠ 1 → q₂ ≠ 1 → |q₁| ≠ |q₂|) :
    (posPrimSolPairs z M).ncard = Nat.ceil ((2 : ℚ) ^ ((n : ℤ) - 1)) := by
  classical
  have hM_pos : 0 < M := by omega
  have hdom : IsDomain (ZRing z) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hM_eq
      rcases hq₁ with rfl | hs₁
      · rcases hq₂ with rfl | hs₂
        · simp at hM_eq; omega
        · exact (isSpecialElem_iff.mp hs₂).1.isDomain
      · exact (isSpecialElem_iff.mp hs₁).1.isDomain
    · exact (hp_irr ⟨0, Nat.pos_of_ne_zero hn0⟩).isDomain
  obtain ⟨β₁, hβ₁_norm, hβ₁_assoc, hβ₁_act, hβ₁_inact⟩ := special_factor_exists hr₁ hq₁
  obtain ⟨β₂, hβ₂_norm, hβ₂_assoc, hβ₂_act, hβ₂_inact⟩ := special_factor_exists hr₂ hq₂
  have hnorm_αi : ∀ i : Fin n, (α i).norm = p i := fun i ↦ intCast_eq_mul_star_iff.mp (hα i)
  let αI : Finset (Fin n) → ZRing z := fun I ↦
    β₁ * β₂ * (∏ i ∈ I, α i ^ k i) * (∏ i ∈ Finset.univ \ I, (star (α i)) ^ k i)
  have hαI_prim : ∀ I : Finset (Fin n), IsPrimSolution z M (αI I) := fun I ↦
    alphaI_isPrimSolution hM_eq hr₁ hr₂ hp_irr hp_ns hα hp_abs hq₁ hq₂ hq_abs
      hβ₁_norm hβ₁_act hβ₁_inact hβ₂_norm hβ₂_act hβ₂_inact I
  have hαI_norm : ∀ I : Finset (Fin n), (αI I).norm = M := fun I ↦
    (isPrimSolution_iff.mp (hαI_prim I)).1
  have hεI_uniq : ∀ I : Finset (Fin n),
      ∃! ε : (ZRing z)ˣ, IsPosPrimSolution z M ((ε : ZRing z) * αI I) := fun I ↦ by
    obtain ⟨ε, hε, hu⟩ :=
      ((coro_pos_sol hz hM_pos).2 (αI I) (isDiophantineSolution_iff.mpr (hαI_norm I))).2.2
        (not_associated_pos_nat_of_isPrimSolution hM_gt1 (hαI_prim I))
    exact ⟨ε,
      isPosPrimSolution_iff_pos_and_prim.mpr
        ⟨hε, isPrimSolution_unit_mul_of_norm_eq (hαI_prim I) (isPosSolution_iff.mp hε).1⟩,
      fun ε' hε' ↦ hu ε' (isPosPrimSolution_iff_pos_and_prim.mp hε').1⟩
  let εI : Finset (Fin n) → (ZRing z)ˣ := fun I ↦ (hεI_uniq I).choose
  have hεI_pp : ∀ I, IsPosPrimSolution z M ((εI I : ZRing z) * αI I) := fun I ↦
    (hεI_uniq I).choose_spec.1
  have hεI_eq : ∀ I (ε : (ZRing z)ˣ), IsPosPrimSolution z M ((ε : ZRing z) * αI I) →
      ε = εI I := fun I ε hε ↦ (hεI_uniq I).choose_spec.2 ε hε
  have hsurj : ∀ γ : ZRing z, IsPosPrimSolution z M γ →
      ∃ I : Finset (Fin n), γ = (εI I : ZRing z) * αI I := by
    intro γ hγ
    obtain ⟨I, u, hu⟩ := alphaI_dvd_of_isPosPrimSolution hdom hM_eq hk hp_irr hp_ns hα hp_abs
      hq₁ hq₂ hq_abs hβ₁_assoc hβ₁_act hβ₁_inact hβ₂_assoc hβ₂_act hβ₂_inact hγ
    have hu_norm : u.norm = 1 := by
      have h1 : γ.norm = (αI I).norm * u.norm := by rw [hu, Nz_lemma_mul]
      rw [(isPosPrimSolution_iff.mp hγ).1, hαI_norm I] at h1
      exact mul_left_cancel₀ hM_pos.ne' (by linarith)
    obtain ⟨v, hv⟩ := isUnit_zRing_iff.mpr (Or.inl hu_norm)
    have hγ_eq : γ = (v : ZRing z) * αI I := by rw [hu, hv, mul_comm]
    exact ⟨I, by rw [hγ_eq, hεI_eq I v (hγ_eq ▸ hγ)]⟩
  have hαi_dvd_αI_iff : ∀ (I : Finset (Fin n)) (i : Fin n), α i ∣ αI I ↔ i ∈ I := by
    intro I i
    refine ⟨fun hdiv ↦ ?_, fun hiI ↦ ?_⟩
    · rcases prime_dvd_alphaI_dichotomy hp_irr hp_ns hα hp_abs hq₁ hq₂
          hβ₁_act hβ₁_inact hβ₂_act hβ₂_inact
          (prime_of_isIrregularElem_of_mul_star (hp_irr i) (hα i)).1 (hnorm_αi i) hdiv
        with ⟨hiI, _⟩ | ⟨_, hd⟩
      · exact hiI
      · exact absurd hd (not_dvd_star_of_not_isSpecialElem (hp_irr i) (hp_ns i) (hα i)).1
    · dsimp only [αI]
      have h1 : α i ∣ α i ^ k i := dvd_pow_self (α i) (by have := hk i; omega)
      have h2 : α i ^ k i ∣ ∏ j ∈ I, α j ^ k j := Finset.dvd_prod_of_mem _ hiI
      exact dvd_trans (dvd_trans h1 h2) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  let f : Finset (Fin n) → Sym2 ℤ := fun I ↦ solPair ((εI I : ZRing z) * αI I)
  have hf_eq_iff : ∀ I J : Finset (Fin n), f I = f J ↔ I = J ∨ I = Finset.univ \ J := by
    intro I J
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases solPair_eq_iff.mp h with heq | hmir
      · left; ext i; rw [← hαi_dvd_αI_iff I i, ← hαi_dvd_αI_iff J i]
        have hass : Associated (αI I) (αI J) := ⟨εI I * (εI J)⁻¹, by
          calc αI I * (((εI I * (εI J)⁻¹ : (ZRing z)ˣ) : ZRing z))
              = ((εI I : ZRing z) * αI I) * ((εI J)⁻¹ : (ZRing z)ˣ) := by
                rw [Units.val_mul]; ring
            _ = ((εI J : ZRing z) * αI J) * ((εI J)⁻¹ : (ZRing z)ˣ) := by rw [← heq]
            _ = (((εI J * (εI J)⁻¹ : (ZRing z)ˣ) : ZRing z)) * αI J := by
                rw [Units.val_mul]; ring
            _ = αI J := by simp⟩
        exact hass.dvd_iff_dvd_right
      · right
        have hass : Associated (αI J) (αI (Finset.univ \ I)) :=
          (mirror_unit_associated_iff hmir).trans
            (star_alphaI_associated (k := k) (α := α) hβ₁_assoc hβ₂_assoc I)
        have hJeq : J = Finset.univ \ I := by
          ext i; rw [← hαi_dvd_αI_iff J i, ← hαi_dvd_αI_iff (Finset.univ \ I) i]
          exact hass.dvd_iff_dvd_right
        rw [hJeq]; ext i; simp
    · rintro (rfl | rfl)
      · rfl
      · obtain ⟨v, hmir⟩ := mirror_unit_mul_of_associated_star (εI J)
          (star_alphaI_associated (k := k) (α := α) hβ₁_assoc hβ₂_assoc J)
        have hv_eq := hεI_eq (Finset.univ \ J) v (hmir ▸ isPosPrimSolution_mirrorConj (hεI_pp J))
        dsimp only [f]; rw [← hv_eq, ← hmir, solPair_mirrorConj]
  have himg_all : posPrimSolPairs z M = Set.range f := by
    ext s; simp only [mem_posPrimSolPairs_iff, Set.mem_range]
    refine ⟨?_, fun ⟨I, h⟩ ↦ ⟨(εI I : ZRing z) * αI I, hεI_pp I, h⟩⟩
    rintro ⟨γ, hγ, rfl⟩
    obtain ⟨I, rfl⟩ := hsurj γ hγ
    exact ⟨I, rfl⟩
  rw [nat_ceil_two_zpow_sub_one n, himg_all]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrange : Set.range f = {f ∅} := by
      ext s; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨I, hI⟩ ↦ by rw [← hI, Subsingleton.elim I ∅], fun h ↦ ⟨∅, h.symm⟩⟩
    rw [hrange, Set.ncard_singleton]; rfl
  · let i₀ : Fin n := ⟨0, hn⟩
    let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun I : Finset (Fin n) ↦ i₀ ∈ I)
    have hrange_eq : Set.range f = f '' (S : Set (Finset (Fin n))) := by
      ext s; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
      refine ⟨?_, fun ⟨I, _, h⟩ ↦ ⟨I, h⟩⟩
      rintro ⟨I, rfl⟩
      by_cases hi : i₀ ∈ I
      · exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · exact ⟨Finset.univ \ I,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩,
          (hf_eq_iff (Finset.univ \ I) I).mpr (Or.inr rfl)⟩
    have hinj : Set.InjOn f (S : Set (Finset (Fin n))) := fun I hI J hJ hIJ ↦
      (hf_eq_iff I J).mp hIJ |>.elim id fun h ↦
        absurd (Finset.mem_filter.mp hJ).2 (Finset.mem_sdiff.mp (h ▸ (Finset.mem_filter.mp hI).2)).2
    rw [hrange_eq, hinj.ncard_image, Set.ncard_coe_finset, card_finset_mem_zero hn]

/-- Main Theorem on positive primitive solutions of $x^2 + zxy + y^2 = M$ (`\label{theo_main}`):
1. For $z \ge 0$ and $M = q_1^{r_1} q_2^{r_2} \prod_{i=1}^n p_i^{k_i} > 1$ with $r_1, r_2 \in
   \{0, 1\}$, $q_j \in \{1\}$ or special (with $|q_1| \ne |q_2|$ when both are special), and
   pairwise $|p_i|$-distinct non-special irregular primes $p_i = \alpha_i \overline{\alpha_i}$
   ($k_i \ge 1$), there are $\lceil 2^{n - 1} \rceil$ positive primitive solution pairs.
2. If a special prime $q$ satisfies $q^2 \mid M$ (in particular $q_j \ne 1$ and $r_j \ge 2$), then
   $x^2 + zxy + y^2 = M$ has no primitive solution.
3. If `ZRing z` is a unique factorization domain and a regular prime $p$ divides $M$, then
   $x^2 + zxy + y^2 = M$ has no primitive solution. -/
theorem theo_main {z : ℤ} :
    (0 ≤ z → ∀ (n : ℕ) {M q₁ q₂ : ℤ} {r₁ r₂ : ℕ} {p : Fin n → ℤ} {k : Fin n → ℕ}
      {α : Fin n → ZRing z},
      1 < M →
      M = q₁ ^ r₁ * q₂ ^ r₂ * ∏ i : Fin n, p i ^ k i →
      r₁ ∈ ({0, 1} : Set ℕ) → r₂ ∈ ({0, 1} : Set ℕ) →
      (∀ i, 1 ≤ k i) →
      (∀ i, IsIrregularElem z (p i)) → (∀ i, ¬IsSpecialElem z (p i)) →
      (∀ i, (p i : ZRing z) = α i * star (α i)) →
      Pairwise (fun i j ↦ |p i| ≠ |p j|) →
      (q₁ = 1 ∨ IsSpecialElem z q₁) → (q₂ = 1 ∨ IsSpecialElem z q₂) →
      (q₁ ≠ 1 → q₂ ≠ 1 → |q₁| ≠ |q₂|) →
      (posPrimSolPairs z M).ncard = Nat.ceil ((2 : ℚ) ^ ((n : ℤ) - 1))) ∧
    (∀ {q M : ℤ}, IsSpecialElem z q → q ^ 2 ∣ M →
      (∀ γ : ZRing z, ¬IsPrimSolution z M γ) ∧ posPrimSolPairs z M = ∅) ∧
    (UniqueFactorizationMonoid (ZRing z) → ∀ {p M : ℤ}, IsRegularElem z p → p ∣ M →
      (∀ γ : ZRing z, ¬IsPrimSolution z M γ) ∧ posPrimSolPairs z M = ∅) := by
  refine ⟨fun hz n {_ _ _ _ _ _ _ _} hM_gt1 hM_eq hr₁ hr₂ hk hp_irr hp_ns hα hp_abs hq₁ hq₂ hq_abs ↦
      theo_main_count hz n hM_gt1 hM_eq hr₁ hr₂ hk hp_irr hp_ns hα hp_abs hq₁ hq₂ hq_abs,
    fun {q M} hq hdvd ↦ ?_,
    fun hUFD {p M} hp hdvd ↦ not_isPrimSolution_of_isRegularElem_dvd hUFD hp hdvd⟩
  refine ⟨fun γ ↦ not_isPrimSolution_of_isSpecialElem_sq_dvd hq hdvd, ?_⟩
  ext s
  simp only [mem_posPrimSolPairs_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨γ, hγ, _⟩
  exact not_isPrimSolution_of_isSpecialElem_sq_dvd hq hdvd
    (isPosPrimSolution_iff_pos_and_prim.mp hγ).2

end Papers.arxiv_2411_00649
