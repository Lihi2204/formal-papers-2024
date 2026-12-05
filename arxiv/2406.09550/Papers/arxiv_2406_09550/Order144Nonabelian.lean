module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs

import PaperLib.Combinatorics.DifferenceSet.Multiplier
import PaperLib.Combinatorics.DifferenceSet.StronglyRegular
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Abelian Nonexistence for `(144, 52, 16, 20)` Partial Difference Sets

This module proves that the `(144, 52, 16, 20)` regular partial difference sets constructed in
Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), are genuinely nonabelian, in Lean with standard Lean axioms:

1. **Sylow decomposition and multiplier constraints (`sylow169MulEquiv`,
   `prod_mem_inv_and_pow_four`, `forall_pow_three_eq_one_of_prod_pds`)**:
   Decomposes any finite abelian group `G` of order `144` as `A × B` with `|A| = 16` and `|B| = 9`,
   and applies Ma's Type II Multiplier Theorem (`t = 17, 49`) together with the fiber
   second-moment identity to force `B ≅ C_3 × C_3` and fix the `B = 1` slice size to `4`.
2. **Integral group-ring cubic congruence and abelian nonexistence
   (`not_isRegularMulPDS_144_52_16_20_of_commGroup`,
   `not_isRegularPDS_144_52_16_20_of_addCommGroup`)**:
   Uses `(E.groupRingSum ℤ) ^ 3 ≡ 1 (mod 3)` in `MonoidAlgebra ℤ (A × B)` to force `3 ∣ c(a)`
   for `a ≠ 1`, yielding a parity and quadratic contradiction on `A`-fibers.

## Main declarations

- `not_isRegularMulPDS_144_52_16_20_of_commGroup`: no finite abelian group admits a regular
  `(144, 52, 16, 20)`-partial difference set.
- `not_isRegularPDS_144_52_16_20_of_addCommGroup`: additive counterpart for `AddCommGroup`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{newPDSsec}`, line 131 (De Winter–Kamischke–Wang abelian nonexistence for
    `(144, 52, 16, 20)`): `not_isRegularMulPDS_144_52_16_20_of_commGroup`,
    `not_isRegularPDS_144_52_16_20_of_addCommGroup`.
-/

public section

namespace Papers.arxiv_2406_09550

open Finset

private lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {g : M} {m : ℕ}
    (hg : g ^ m = 1) (n : ℕ) : g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

private lemma mem_iff_pow_mem_of_coprime {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsTypeIIMulPDS v k l m)
    {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) (g : G) :
    g ^ t ∈ D ↔ g ∈ D := by
  have himg := PaperLib.Finset.IsTypeIIMulPDS.image_pow_eq_self hD ht
  constructor
  · intro h
    rw [← himg, mem_image] at h
    rcases h with ⟨d, hd, hdt⟩
    exact (PaperLib.MulEquiv.powMulEquiv ht).injective hdt ▸ hd
  · intro hg
    rw [← himg]
    exact mem_image_of_mem _ hg

private def expSubgroup (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G where
  carrier := {g : G | g ^ n = 1}
  mul_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]
  one_mem' := one_pow n
  inv_mem' {a} ha := by dsimp at ha ⊢; rw [inv_pow, ha, inv_one]

private def sylow169MulEquiv {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 144) :
    expSubgroup G 16 × expSubgroup G 9 ≃* G where
  toFun p := p.1.1 * p.2.1
  invFun g :=
    (⟨g ^ 81, by
        change (g ^ 81) ^ 16 = 1
        rw [← pow_mul, show 81 * 16 = 144 * 9 by rfl, pow_mul, ← hcard, pow_card_eq_one,
          one_pow]⟩,
     ⟨g ^ 64, by
        change (g ^ 64) ^ 9 = 1
        rw [← pow_mul, show 64 * 9 = 144 * 4 by rfl, pow_mul, ← hcard, pow_card_eq_one,
          one_pow]⟩)
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    change u ^ 16 = 1 at hu
    change v ^ 9 = 1 at hv
    ext
    · dsimp only
      rw [mul_pow, show 81 = 16 * 5 + 1 by rfl, pow_add, pow_mul, hu, one_pow, one_mul, pow_one,
        show 16 * 5 + 1 = 9 * 9 by rfl, pow_mul, hv, one_pow, mul_one]
    · dsimp only
      rw [mul_pow, show 64 = 16 * 4 by rfl, pow_mul, hu, one_pow, one_mul,
        show 16 * 4 = 9 * 7 + 1 by rfl, pow_add, pow_mul, hv, one_pow, one_mul, pow_one]
  right_inv g := by
    dsimp only
    rw [← pow_add, show 81 + 64 = 144 + 1 by rfl, pow_add, pow_one, ← hcard, pow_card_eq_one,
      one_mul]
  map_mul' p₁ p₂ := (mul_mul_mul_comm p₁.1.1 p₁.2.1 p₂.1.1 p₂.2.1).symm

private lemma card_expSubgroup_16_and_9 {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 144) :
    let _ : Fintype (expSubgroup G 16) := Fintype.ofFinite _
    let _ : Fintype (expSubgroup G 9) := Fintype.ofFinite _
    @Fintype.card (expSubgroup G 16) (Fintype.ofFinite _) = 16 ∧
      @Fintype.card (expSubgroup G 9) (Fintype.ofFinite _) = 9 := by
  let _ : Fintype (expSubgroup G 16) := Fintype.ofFinite _
  let _ : Fintype (expSubgroup G 9) := Fintype.ofFinite _
  have hmul : Fintype.card (expSubgroup G 16) * Fintype.card (expSubgroup G 9) = 144 := by
    rw [← Fintype.card_prod, Fintype.card_congr (sylow169MulEquiv hcard).toEquiv, hcard]
  have hnot3 : ¬ 3 ∣ Fintype.card (expSubgroup G 16) := by
    intro hdvd
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
    have hu16 : u ^ 16 = 1 := Subtype.ext u.2
    have hdvd16 : orderOf u ∣ 16 := orderOf_dvd_of_pow_eq_one hu16
    rw [hu] at hdvd16
    omega
  have hnot2 : ¬ 2 ∣ Fintype.card (expSubgroup G 9) := by
    intro hdvd
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    have hv9 : v ^ 9 = 1 := Subtype.ext v.2
    have hdvd9 : orderOf v ∣ 9 := orderOf_dvd_of_pow_eq_one hv9
    rw [hv] at hdvd9
    omega
  set a := Fintype.card (expSubgroup G 16)
  set b := Fintype.card (expSubgroup G 9)
  have ha_le : a ≤ 144 := Nat.le_of_dvd (by decide) ⟨b, hmul.symm⟩
  have hb_le : b ≤ 144 := Nat.le_of_dvd (by decide) ⟨a, ((mul_comm b a).trans hmul).symm⟩
  have hcheck : ∀ x : Fin 145, ∀ y : Fin 145,
      x.1 * y.1 = 144 → ¬ (3 ∣ x.1) → ¬ (2 ∣ y.1) → x.1 = 16 ∧ y.1 = 9 := by
    intro x
    have hx : x.1 * (144 / x.1) = 144 → ¬ (3 ∣ x.1) → ¬ (2 ∣ (144 / x.1)) →
        x.1 = 16 ∧ 144 / x.1 = 9 := by
      revert x; decide
    intro y hxy hx3 hy2
    have hx0 : 0 < x.1 := by omega
    have hy_eq : y.1 = 144 / x.1 := (Nat.div_eq_of_eq_mul_right hx0 hxy.symm).symm
    rw [hy_eq] at hy2 ⊢
    exact hx (hy_eq ▸ hxy) hx3 hy2
  exact hcheck ⟨a, by omega⟩ ⟨b, by omega⟩ hmul hnot3 hnot2

private lemma prod_mem_inv_and_pow_four {A B : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    [CommGroup B] [Fintype B] [DecidableEq B] (ha16 : ∀ a : A, a ^ 16 = 1)
    (hb9 : ∀ b : B, b ^ 9 = 1) {E : Finset (A × B)}
    (hE : E.IsRegularMulPDS 144 52 16 20) :
    (∀ a : A, ∀ b : B, (a, b⁻¹) ∈ E ↔ (a, b) ∈ E) ∧
      (∀ a : A, ∀ b : B, (a, b ^ 4) ∈ E ↔ (a, b) ∈ E) := by
  have hII : E.IsTypeIIMulPDS 144 52 16 20 := ⟨hE, ⟨12, by decide⟩⟩
  have hc17 : Nat.Coprime 17 (Fintype.card (A × B)) := by
    rw [hE.isMulPartialDifferenceSet.card_group]; decide
  have hc49 : Nat.Coprime 49 (Fintype.card (A × B)) := by
    rw [hE.isMulPartialDifferenceSet.card_group]; decide
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hp : ((a, b) : A × B) ^ 17 = (a, b⁻¹) := by
      ext
      · change a ^ 17 = a
        rw [show 17 = 16 + 1 by rfl, pow_add, ha16 a, one_mul, pow_one]
      · change b ^ 17 = b⁻¹
        apply mul_left_cancel (a := b)
        rw [← pow_succ', show 17 + 1 = 9 * 2 by rfl, pow_mul, hb9 b, one_pow, mul_inv_cancel]
    rw [← hp]
    exact mem_iff_pow_mem_of_coprime hII hc17 (a, b)
  · have hp : ((a, b) : A × B) ^ 49 = (a, b ^ 4) := by
      ext
      · change a ^ 49 = a
        rw [show 49 = 16 * 3 + 1 by rfl, pow_add, pow_mul, ha16 a, one_pow, one_mul, pow_one]
      · change b ^ 49 = b ^ 4
        rw [show 49 = 9 * 5 + 4 by rfl, pow_add, pow_mul, hb9 b, one_pow, one_mul]
    rw [← hp]
    exact mem_iff_pow_mem_of_coprime hII hc49 (a, b)

private lemma card_univ_filter_snd_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (b : B) : #((univ : Finset (A × B)).filter fun p ↦ p.2 = b) = Fintype.card A := by
  classical
  rw [← card_univ]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    rw [mem_filter] at h₁ h₂
    exact Prod.ext rfl (h₁.2.trans h₂.2.symm)
  · intro a _
    exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

private lemma card_univ_filter_fst_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) : #((univ : Finset (A × B)).filter fun p ↦ p.1 = a) = Fintype.card B := by
  classical
  rw [← card_univ]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ mem_univ _) ?_ ?_
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
    rw [mem_filter] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) rfl
  · intro b _
    exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

private lemma forall_pow_three_eq_one_of_prod_pds {A B : Type*}
    [CommGroup A] [Fintype A] [DecidableEq A]
    [CommGroup B] [Fintype B] [DecidableEq B]
    (hcardA : Fintype.card A = 16) (ha16 : ∀ a : A, a ^ 16 = 1)
    (hcardB : Fintype.card B = 9) (hb9 : ∀ b : B, b ^ 9 = 1)
    {E : Finset (A × B)} (hE : E.IsRegularMulPDS 144 52 16 20) :
    ∀ b : B, b ^ 3 = 1 := by
  by_contra! hex
  rcases hex with ⟨v₀, hv₀⟩
  obtain ⟨hinvB, hpow4B⟩ := prod_mem_inv_and_pow_four ha16 hb9 hE
  have hord9 : orderOf v₀ = 9 := by
    have hdvd : orderOf v₀ ∣ 9 := orderOf_dvd_of_pow_eq_one (hb9 v₀)
    have hpos : 0 < orderOf v₀ := orderOf_pos v₀
    have hle : orderOf v₀ ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    rcases hdvd with ⟨q, hq⟩
    interval_cases d : orderOf v₀ <;> try omega
    · exact False.elim (hv₀ (by simp [orderOf_eq_one_iff.mp d]))
    · exact False.elim (hv₀ (d ▸ pow_orderOf_eq_one v₀))
  have hinj9 : Function.Injective (fun i : Fin 9 ↦ v₀ ^ i.1) := by
    have hlt_ne : ∀ i j : Fin 9, i.1 < j.1 → v₀ ^ i.1 ≠ v₀ ^ j.1 := fun i j hlt hij ↦ by
      have hsub : v₀ ^ (j.1 - i.1) = 1 := mul_left_cancel (a := v₀ ^ i.1)
        (by rw [← pow_add, Nat.add_sub_of_le hlt.le, hij, mul_one])
      have hdvd := hord9 ▸ orderOf_dvd_of_pow_eq_one hsub
      have := Nat.le_of_dvd (by omega) hdvd; omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hlt_ne i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hlt_ne j i hgt hij.symm)
  let eqv9 : Fin 9 ≃ B := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj9, by simp [hcardB]⟩)
  let r : B → ℕ := fun b ↦ #(E.filter fun p ↦ p.2 = b)
  have hr_inv : ∀ b : B, r b⁻¹ = r b := fun b ↦ by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2⁻¹)) ?_ ?_ ?_
    · rintro ⟨a, b'⟩ hp; rw [mem_filter] at hp ⊢
      exact ⟨(hinvB a b').mpr hp.1, by rw [hp.2, inv_inv]⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      injection h with ha hb
      exact Prod.ext ha (inv_injective hb)
    · rintro ⟨a, b'⟩ hp; rw [mem_filter] at hp
      exact ⟨(a, b'⁻¹), mem_filter.mpr ⟨(hinvB a b').mpr hp.1, congrArg (·⁻¹) hp.2⟩, by simp⟩
  have hr_pow4 : ∀ b : B, r (b ^ 4) = r b := fun b ↦ by
    have hy74 : ∀ y : B, (y ^ 7) ^ 4 = y := fun y ↦ by
      rw [← pow_mul, show 7 * 4 = 9 * 3 + 1 by rfl, pow_add, pow_mul, hb9 y, one_pow, one_mul,
        pow_one]
    have hy47 : ∀ y : B, (y ^ 4) ^ 7 = y := fun y ↦ by
      rw [← pow_mul, show 4 * 7 = 9 * 3 + 1 by rfl, pow_add, pow_mul, hb9 y, one_pow, one_mul,
        pow_one]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 ^ 7)) ?_ ?_ ?_
    · rintro ⟨a, b'⟩ hp; rw [mem_filter] at hp ⊢
      exact ⟨(hpow4B a (b' ^ 7)).mp (by rw [hy74]; exact hp.1), by rw [hp.2, hy47]⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; injection h with ha hb
      have h4 := congrArg (· ^ 4) hb; dsimp at h4; rw [hy74, hy74] at h4; exact Prod.ext ha h4
    · rintro ⟨a, b'⟩ hp; rw [mem_filter] at hp
      exact ⟨(a, b' ^ 4), mem_filter.mpr ⟨(hpow4B a b').mpr hp.1, congrArg (· ^ 4) hp.2⟩,
        Prod.ext rfl (hy47 b')⟩
  have hinv_pow : ∀ k ≤ 9, (v₀ ^ k)⁻¹ = v₀ ^ (9 - k) := fun k hk ↦
    mul_left_cancel (a := v₀ ^ k)
      (by rw [mul_inv_cancel, ← pow_add, Nat.add_sub_of_le hk, hb9 v₀])
  have hr6 : r (v₀ ^ 6) = r (v₀ ^ 3) := by rw [← hinv_pow 3 (by decide), hr_inv]
  have hr4 : r (v₀ ^ 4) = r v₀ := hr_pow4 v₀
  have hr7 : r (v₀ ^ 7) = r v₀ := by
    have h16 : (v₀ ^ 4) ^ 4 = v₀ ^ 7 := by
      rw [← pow_mul, show 4 * 4 = 9 + 7 by rfl, pow_add, hb9 v₀, one_mul]
    rw [← h16, hr_pow4, hr4]
  have hr8 : r (v₀ ^ 8) = r v₀ := by
    rw [show v₀ ^ 8 = (v₀ ^ 1)⁻¹ from (hinv_pow 1 (by decide)).symm, pow_one, hr_inv]
  have hr5 : r (v₀ ^ 5) = r v₀ := by
    rw [show v₀ ^ 5 = (v₀ ^ 4)⁻¹ from (hinv_pow 4 (by decide)).symm, hr_inv, hr4]
  have hr2 : r (v₀ ^ 2) = r v₀ := by
    rw [show v₀ ^ 2 = (v₀ ^ 7)⁻¹ from (hinv_pow 7 (by decide)).symm, hr_inv, hr7]
  have hsum1 : ∑ b : B, r b = 52 := by
    have hpart := card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := (univ : Finset B))
      (fun _ _ ↦ mem_univ _)
    simpa [r, hE.isMulPartialDifferenceSet.card] using hpart.symm
  have hsum2 := hE.sum_sq_card_fiber_eq (MonoidHom.snd A B)
  change ∑ b : B, (r b) ^ 2 =
    52 + 16 * r 1 + 20 * (#((univ : Finset (A × B)).filter fun p ↦ p.2 = 1) - 1 - r 1) at hsum2
  rw [card_univ_filter_snd_eq, hcardA] at hsum2
  have hr1_le : r 1 ≤ 15 := by
    let K₁ : Finset (A × B) := (univ : Finset (A × B)).filter fun p ↦ p.2 = 1
    have h1K : (1 : A × B) ∈ K₁ := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hsub : E.filter (fun p ↦ p.2 = 1) ⊆ K₁.erase 1 := fun p hp ↦ by
      rw [mem_filter] at hp
      exact mem_erase.mpr ⟨fun h ↦ hE.one_notMem (h ▸ hp.1), mem_filter.mpr ⟨mem_univ p, hp.2⟩⟩
    have hle := card_le_card hsub
    rwa [card_erase_of_mem h1K, card_univ_filter_snd_eq, hcardA] at hle
  rw [← Equiv.sum_comp eqv9] at hsum1 hsum2
  have hfin9 : ∀ f : Fin 9 → ℕ, ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
    ring
  have heqv : (eqv9 0 = 1) ∧ (eqv9 1 = v₀) ∧ (eqv9 2 = v₀ ^ 2) ∧ (eqv9 3 = v₀ ^ 3) ∧
      (eqv9 4 = v₀ ^ 4) ∧ (eqv9 5 = v₀ ^ 5) ∧ (eqv9 6 = v₀ ^ 6) ∧ (eqv9 7 = v₀ ^ 7) ∧
      (eqv9 8 = v₀ ^ 8) :=
    ⟨pow_zero v₀, pow_one v₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hexp1 : (∑ i : Fin 9, r (eqv9 i)) = r 1 + 2 * r (v₀ ^ 3) + 6 * r v₀ := by
    rcases heqv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hfin9, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr2, hr4, hr5, hr6, hr7, hr8]; ring
  have hexp2 : (∑ i : Fin 9, (r (eqv9 i)) ^ 2) =
      (r 1) ^ 2 + 2 * (r (v₀ ^ 3)) ^ 2 + 6 * (r v₀) ^ 2 := by
    rcases heqv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hfin9, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr2, hr4, hr5, hr6, hr7, hr8]; ring
  rw [hexp1] at hsum1; rw [hexp2] at hsum2
  set x := r 1; set y := r (v₀ ^ 3); set z := r v₀
  have hlinZ : (x : ℤ) + 2 * y + 6 * z - 52 = 0 := by omega
  have hsqZ : (x : ℤ) ^ 2 + 2 * (y : ℤ) ^ 2 + 6 * (z : ℤ) ^ 2 + 4 * x - 352 = 0 := by
    have hc := congrArg (Nat.cast (R := ℤ)) hsum2
    push_cast [Nat.cast_sub hr1_le] at hc; linarith
  have hid : (3 : ℤ) * (4 * ((y : ℤ) - z) ^ 2 + 3 * (x : ℤ) ^ 2 - 24 * x) = 112 := by
    linear_combination 8 * hsqZ - (2 * (y : ℤ) + 6 * z + 52 - x) * hlinZ
  omega

private lemma nonempty_mulEquiv_zmod3_prod {B : Type*} [CommGroup B] [Fintype B]
    (hcardB : Fintype.card B = 9) (hb3 : ∀ b : B, b ^ 3 = 1) :
    Nonempty (Multiplicative (ZMod 3 × ZMod 3) ≃* B) := by
  classical
  have _ : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₁, hw₁⟩ := exists_ne (1 : B)
  let S₁ : Finset B := {1, w₁, w₁ ^ 2}
  have hcardS₁ : #S₁ ≤ 3 :=
    (card_insert_le 1 _).trans (Nat.add_le_add_right ((card_insert_le w₁ _).trans (by simp)) 1)
  have hex₂ : (univ \ S₁).Nonempty := by
    rw [← Finset.card_pos, card_sdiff_of_subset (subset_univ S₁), card_univ, hcardB]; omega
  rcases hex₂ with ⟨w₂, hw₂_mem⟩
  have hw₂_not : w₂ ∉ S₁ := (mem_sdiff.mp hw₂_mem).2
  let ψ : Multiplicative (ZMod 3 × ZMod 3) →* B :=
    { toFun := fun q ↦ w₁ ^ (Multiplicative.toAdd q).1.val * w₂ ^ (Multiplicative.toAdd q).2.val
      map_one' := by change w₁ ^ (0 : ZMod 3).val * w₂ ^ (0 : ZMod 3).val = 1; simp
      map_mul' := fun q₁ q₂ ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ZMod.val_add,
          pow_mod_eq_of_pow_eq_one (hb3 w₁), pow_mod_eq_of_pow_eq_one (hb3 w₂),
          pow_add, pow_add, mul_mul_mul_comm] }
  have hw₁_pow_mem : ∀ k : ℕ, w₁ ^ k ∈ S₁ := fun k ↦ by
    rw [← pow_mod_eq_of_pow_eq_one (hb3 w₁) k]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp [S₁, h]
  have hzmod3_sq : ∀ z : ZMod 3, z ≠ 0 → (z.val * z.val) % 3 = 1 := by decide
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq; rw [MonoidHom.mem_ker] at hq
    set x : ZMod 3 := (Multiplicative.toAdd q).1
    set y : ZMod 3 := (Multiplicative.toAdd q).2
    change w₁ ^ x.val * w₂ ^ y.val = 1 at hq
    have hy0 : y = 0 := by
      by_contra hny
      have hp : (w₁ ^ x.val * w₂ ^ y.val) ^ y.val = (1 : B) ^ y.val := congrArg (· ^ y.val) hq
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mod_eq_of_pow_eq_one (hb3 w₂) (y.val * y.val),
        hzmod3_sq y hny, pow_one, one_pow] at hp
      have hw₂_eq : w₂ = w₁ ^ (2 * (x.val * y.val)) :=
        mul_left_cancel (a := w₁ ^ (x.val * y.val))
          (by rw [hp, ← pow_add, show x.val * y.val + 2 * (x.val * y.val) = 3 * (x.val * y.val)
            by ring, pow_mul, hb3 w₁, one_pow])
      exact hw₂_not (hw₂_eq ▸ hw₁_pow_mem _)
    have hx0 : x = 0 := by
      rw [hy0] at hq; change w₁ ^ x.val * w₂ ^ 0 = 1 at hq; rw [pow_zero, mul_one] at hq
      by_contra hnx
      have hp : (w₁ ^ x.val) ^ x.val = (1 : B) ^ x.val := congrArg (· ^ x.val) hq
      rw [← pow_mul, ← pow_mod_eq_of_pow_eq_one (hb3 w₁) (x.val * x.val), hzmod3_sq x hnx,
        pow_one, one_pow] at hp
      exact hw₁ hp
    exact Multiplicative.toAdd.injective (Prod.ext hx0 hy0)
  have hcard_dom : Fintype.card (Multiplicative (ZMod 3 × ZMod 3)) = Fintype.card B := by
    rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, hcardB]
  exact ⟨MulEquiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, hcard_dom⟩)⟩

private abbrev B33 : Type := Multiplicative (ZMod 3 × ZMod 3)

private def linHom3 (c₁ c₂ : ZMod 3) : B33 →* Multiplicative (ZMod 3) where
  toFun q :=
    Multiplicative.ofAdd (c₁ * (Multiplicative.toAdd q).1 + c₂ * (Multiplicative.toAdd q).2)
  map_one' := by change Multiplicative.ofAdd (c₁ * 0 + c₂ * 0) = 1; simp
  map_mul' q₁ q₂ := by
    change Multiplicative.ofAdd
        (c₁ * ((Multiplicative.toAdd q₁).1 + (Multiplicative.toAdd q₂).1) +
         c₂ * ((Multiplicative.toAdd q₁).2 + (Multiplicative.toAdd q₂).2)) =
      Multiplicative.ofAdd
        ((c₁ * (Multiplicative.toAdd q₁).1 + c₂ * (Multiplicative.toAdd q₁).2) +
         (c₁ * (Multiplicative.toAdd q₂).1 + c₂ * (Multiplicative.toAdd q₂).2))
    congr 1; ring

private lemma card_univ_filter_hom_zmod3 {A : Type*} [Fintype A]
    (hcardA : Fintype.card A = 16) (L : B33 →* Multiplicative (ZMod 3))
    (hker3 : #((univ : Finset B33).filter fun q ↦ L q = 1) = 3) :
    #((univ : Finset (A × B33)).filter fun p ↦ L p.2 = 1) = 48 := by
  classical
  have hprod : ((univ : Finset (A × B33)).filter fun p ↦ L p.2 = 1) =
      (univ : Finset A) ×ˢ ((univ : Finset B33).filter fun q ↦ L q = 1) := by ext ⟨a, q⟩; simp
  rw [hprod, card_product, card_univ, hcardA, hker3]

private lemma fiber_zmod3_twelve_or_twenty {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hcardA : Fintype.card A = 16) {E : Finset (A × B33)}
    (hE : E.IsRegularMulPDS 144 52 16 20)
    (hinvB : ∀ a : A, ∀ q : B33, (a, q⁻¹) ∈ E ↔ (a, q) ∈ E)
    (L : B33 →* Multiplicative (ZMod 3))
    (hker3 : #((univ : Finset B33).filter fun q ↦ L q = 1) = 3) :
    #(E.filter fun p ↦ L p.2 = 1) = 12 ∨ #(E.filter fun p ↦ L p.2 = 1) = 20 := by
  let π : A × B33 →* Multiplicative (ZMod 3) := L.comp (MonoidHom.snd A B33)
  let f : Multiplicative (ZMod 3) → ℕ := fun z ↦ #(E.filter fun p ↦ π p = z)
  have hf12 : f (Multiplicative.ofAdd 2) = f (Multiplicative.ofAdd 1) := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2⁻¹)) ?_ ?_ ?_
    · rintro ⟨a, q⟩ hp; rw [mem_filter] at hp ⊢
      refine ⟨(hinvB a q).mpr hp.1, ?_⟩
      change L q⁻¹ = Multiplicative.ofAdd 1
      rw [map_inv, show L q = Multiplicative.ofAdd 2 from hp.2]; decide
    · rintro ⟨a₁, q₁⟩ _ ⟨a₂, q₂⟩ _ h
      injection h with ha hq
      exact Prod.ext ha (inv_injective hq)
    · rintro ⟨a, q⟩ hp; rw [mem_filter] at hp
      refine ⟨(a, q⁻¹), mem_filter.mpr ⟨(hinvB a q).mpr hp.1, ?_⟩, by simp⟩
      change L q⁻¹ = Multiplicative.ofAdd 2
      rw [map_inv, show L q = Multiplicative.ofAdd 1 from hp.2]; decide
  have huniv3 : (univ : Finset (Multiplicative (ZMod 3))) =
      {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide
  have hsum1 : ∑ z : Multiplicative (ZMod 3), f z = 52 := by
    have hpart := card_eq_sum_card_fiberwise (f := π) (s := E)
      (t := (univ : Finset (Multiplicative (ZMod 3)))) (fun _ _ ↦ mem_univ _)
    simpa [f, hE.isMulPartialDifferenceSet.card] using hpart.symm
  have hsum2 := hE.sum_sq_card_fiber_eq π
  change ∑ z : Multiplicative (ZMod 3), (f z) ^ 2 = 52 + 16 * f 1 +
      20 * (#((univ : Finset (A × B33)).filter fun p ↦ L p.2 = 1) - 1 - f 1) at hsum2
  rw [card_univ_filter_hom_zmod3 hcardA L hker3] at hsum2
  have hf1_le : f 1 ≤ 47 := by
    let KL : Finset (A × B33) := (univ : Finset (A × B33)).filter fun p ↦ L p.2 = 1
    have h1KL : (1 : A × B33) ∈ KL := mem_filter.mpr ⟨mem_univ _, map_one L⟩
    have hsub : E.filter (fun p ↦ π p = 1) ⊆ KL.erase 1 := fun p hp ↦ by
      rw [mem_filter] at hp
      exact mem_erase.mpr ⟨fun h ↦ hE.one_notMem (h ▸ hp.1), mem_filter.mpr ⟨mem_univ p, hp.2⟩⟩
    have hle := card_le_card hsub
    rwa [card_erase_of_mem h1KL, card_univ_filter_hom_zmod3 hcardA L hker3] at hle
  have hd1 : (1 : Multiplicative (ZMod 3)) ∉
      ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} : Finset (Multiplicative (ZMod 3))) := by
    decide
  have hd2 : Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd 2 := by decide
  have hexp1 : ∑ z : Multiplicative (ZMod 3), f z = f 1 + 2 * f (Multiplicative.ofAdd 1) := by
    rw [huniv3, sum_insert hd1, sum_pair hd2, hf12]; ring
  have hexp2 : ∑ z : Multiplicative (ZMod 3), (f z) ^ 2 =
      (f 1) ^ 2 + 2 * (f (Multiplicative.ofAdd 1)) ^ 2 := by
    rw [huniv3, sum_insert hd1, sum_pair hd2, hf12]; ring
  rw [hexp1] at hsum1; rw [hexp2] at hsum2
  set S := f 1; set t := f (Multiplicative.ofAdd 1)
  have hlinZ : (S : ℤ) + 2 * t = 52 := by exact_mod_cast hsum1
  have hsqZ : (S : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 = 52 + 16 * (S : ℤ) + 20 * (47 - (S : ℤ)) := by
    have hc := congrArg (Nat.cast (R := ℤ)) hsum2
    push_cast [Nat.cast_sub hf1_le] at hc; exact hc
  have hquad : ((S : ℤ) - 12) * ((S : ℤ) - 20) = 0 := by nlinarith
  change S = 12 ∨ S = 20
  rcases mul_eq_zero.mp hquad with h12 | h20
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private lemma card_fiber_snd_one_eq_four {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hcardA : Fintype.card A = 16) {E : Finset (A × B33)}
    (hE : E.IsRegularMulPDS 144 52 16 20)
    (hinvB : ∀ a : A, ∀ q : B33, (a, q⁻¹) ∈ E ↔ (a, q) ∈ E) :
    #(E.filter fun p ↦ p.2 = 1) = 4 := by
  have hS₀ := fiber_zmod3_twelve_or_twenty hcardA hE hinvB (linHom3 1 0) (by decide)
  have hS₁ := fiber_zmod3_twelve_or_twenty hcardA hE hinvB (linHom3 0 1) (by decide)
  have hS₂ := fiber_zmod3_twelve_or_twenty hcardA hE hinvB (linHom3 1 1) (by decide)
  have hS₃ := fiber_zmod3_twelve_or_twenty hcardA hE hinvB (linHom3 1 2) (by decide)
  have hpt : ∀ q : B33, (if linHom3 1 0 q = 1 then 1 else 0) +
      (if linHom3 0 1 q = 1 then 1 else 0) + (if linHom3 1 1 q = 1 then 1 else 0) +
      (if linHom3 1 2 q = 1 then 1 else 0) = 3 * (if q = 1 then 1 else 0) + 1 := by decide
  have hcf : ∀ P : (A × B33) → Prop, [DecidablePred P] →
      #(E.filter P) = ∑ p ∈ E, if P p then 1 else 0 := fun P _ ↦ by
    rw [sum_boole, Nat.cast_id]
  have hsum4 : #(E.filter fun p ↦ linHom3 1 0 p.2 = 1) +
      #(E.filter fun p ↦ linHom3 0 1 p.2 = 1) + #(E.filter fun p ↦ linHom3 1 1 p.2 = 1) +
      #(E.filter fun p ↦ linHom3 1 2 p.2 = 1) = 3 * #(E.filter fun p ↦ p.2 = 1) + 52 := by
    rw [hcf, hcf, hcf, hcf, hcf, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      sum_congr rfl (fun p _ ↦ hpt p.2), sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
      mul_one, hE.isMulPartialDifferenceSet.card]
  rcases hS₀ with h0 | h0 <;> rcases hS₁ with h1 | h1 <;>
    rcases hS₂ with h2 | h2 <;> rcases hS₃ with h3 | h3 <;> omega

private lemma groupRingSum_mul_univ_int {H : Type*} [Group H] [Fintype H] (S : Finset H) :
    S.groupRingSum ℤ * (univ : Finset H).groupRingSum ℤ =
      (#S : ℤ) * (univ : Finset H).groupRingSum ℤ := by
  classical
  ext x : 2
  rw [coeff_groupRingSum_mul, ← zsmul_eq_mul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_groupRingSum]
  simp only [mem_univ, ↓reduceIte, smul_eq_mul, mul_one, Nat.cast_inj]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨s, u⟩ hp; rw [mem_filter, mem_product] at hp; exact hp.1.1
  · rintro ⟨s₁, u₁⟩ hp₁ ⟨s₂, u₂⟩ hp₂ (rfl : s₁ = s₂)
    rw [mem_filter] at hp₁ hp₂
    exact Prod.ext rfl (mul_left_cancel (hp₁.2.trans hp₂.2.symm))
  · intro s hs
    exact ⟨(s, s⁻¹ * x), mem_filter.mpr ⟨mem_product.mpr ⟨hs, mem_univ _⟩,
      mul_inv_cancel_left s x⟩, rfl⟩

private lemma exists_groupRingSum_int_cube {H : Type*} [CommGroup H] (S : Finset H) :
    ∃ r : MonoidAlgebra ℤ H,
      (S.groupRingSum ℤ) ^ 3 = (∑ p ∈ S, MonoidAlgebra.single (p ^ 3) (1 : ℤ)) + 3 * r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by rw [groupRingSum_empty, zero_pow (by decide), sum_empty, mul_zero, add_zero]⟩
  | insert p s hp ih =>
    rcases ih with ⟨r, hr⟩
    set a := MonoidAlgebra.single p (1 : ℤ); set b := s.groupRingSum ℤ
    refine ⟨r + a ^ 2 * b + a * b ^ 2, ?_⟩
    rw [groupRingSum_insert_of_notMem ℤ hp, sum_insert hp]
    have ha3 : a ^ 3 = MonoidAlgebra.single (p ^ 3) (1 : ℤ) := by
      rw [MonoidAlgebra.single_pow, one_pow]
    linear_combination hr + ha3

private lemma exists_groupRingSum_cube_sub_one_eq_three_mul {H : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] {E : Finset H} (hE : E.IsRegularMulPDS 144 52 16 20) :
    ∃ q : MonoidAlgebra ℤ H, (E.groupRingSum ℤ) ^ 3 = 1 + 3 * q := by
  have hsq := hE.groupRingSum_sq_eq
  rw [groupRingSum_sdiff ℤ (subset_univ ({1} ∪ E)),
    groupRingSum_union_of_disjoint ℤ (disjoint_singleton_left.mpr hE.one_notMem),
    groupRingSum_singleton] at hsq
  set e := E.groupRingSum ℤ; set g := (univ : Finset H).groupRingSum ℤ
  have h1 : MonoidAlgebra.single (1 : H) (1 : ℤ) = 1 := rfl
  rw [h1, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at hsq
  have heg : e * g = 52 * g := by
    rw [groupRingSum_mul_univ_int, hE.isMulPartialDifferenceSet.card]
    norm_num
    rfl
  exact ⟨-43 + 16 * e + 320 * g, by linear_combination (e - 4) * hsq + 20 * heg⟩

private lemma coeff_finset_sum_int {H ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℤ H) (h : H) :
    (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, sum_insert hi]

private lemma dvd_three_card_fiber_fst_of_ne_one {A : Type*} [CommGroup A] [Fintype A]
    [DecidableEq A] (ha16 : ∀ a : A, a ^ 16 = 1) {E : Finset (A × B33)}
    (hE : E.IsRegularMulPDS 144 52 16 20) {a : A} (ha1 : a ≠ 1) :
    3 ∣ #(E.filter fun p ↦ p.1 = a) := by
  obtain ⟨r, hr⟩ := exists_groupRingSum_int_cube E
  obtain ⟨q, hq⟩ := exists_groupRingSum_cube_sub_one_eq_three_mul hE
  have heq := hr.symm.trans hq
  have ha3_inj : ∀ x y : A, x ^ 3 = y ^ 3 → x = y := fun x y hxy ↦ by
    have h11 := congrArg (· ^ 11) hxy
    have hx : ∀ u : A, (u ^ 3) ^ 11 = u := fun u ↦ by
      rw [← pow_mul, show 3 * 11 = 16 * 2 + 1 by rfl, pow_add, pow_mul, ha16 u, one_pow, one_mul,
        pow_one]
    rwa [hx, hx] at h11
  have ha3_ne : (a ^ 3, (1 : B33)) ≠ 1 := fun h ↦
    ha1 (ha3_inj a 1 (by simpa using congrArg Prod.fst h))
  have hb33_cube : ∀ u : B33, u ^ 3 = 1 := by decide
  have hc := congrArg (fun x : MonoidAlgebra ℤ (A × B33) ↦ x.coeff (a ^ 3, 1)) heq
  have h3mul : ∀ m : MonoidAlgebra ℤ (A × B33),
      (3 * m).coeff (a ^ 3, 1) = 3 * m.coeff (a ^ 3, 1) := fun m ↦ by
    rw [show (3 : MonoidAlgebra ℤ (A × B33)) * m = (3 : ℤ) • m by rw [zsmul_eq_mul]; norm_num,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    h3mul, h3mul, coeff_finset_sum_int] at hc
  have h1_zero : (1 : MonoidAlgebra ℤ (A × B33)).coeff (a ^ 3, 1) = 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha3_ne.symm]
  have hsum_coeff : (∑ p ∈ E, (MonoidAlgebra.single (p ^ 3) (1 : ℤ)).coeff (a ^ 3, 1)) =
      (#(E.filter fun p ↦ p.1 = a) : ℤ) := by
    have hterm : ∀ p ∈ E, (MonoidAlgebra.single (p ^ 3) (1 : ℤ)).coeff (a ^ 3, 1) =
        if p.1 = a then 1 else 0 := fun p _ ↦ by
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
        show p ^ 3 = (p.1 ^ 3, 1) from Prod.ext rfl (hb33_cube p.2)]
      by_cases hpa : p.1 = a
      · subst hpa; simp
      · have hne3 : p.1 ^ 3 ≠ a ^ 3 := fun h ↦ hpa (ha3_inj p.1 a h)
        simp [hpa, hne3]
    rw [sum_congr rfl hterm, sum_boole]
  rw [h1_zero, hsum_coeff] at hc
  exact Int.natCast_dvd_natCast.mp
    ⟨q.coeff (a ^ 3, 1) - r.coeff (a ^ 3, 1), by push_cast; linarith⟩

private lemma b33_parity_card_filter {P : B33 → Prop} [DecidablePred P]
    (hinv : ∀ q : B33, P q⁻¹ ↔ P q) :
    (#((univ : Finset B33).filter P) % 2 = 1 ↔ P 1) ∧
      (¬ P 1 → Even #((univ : Finset B33).filter P) ∧ #((univ : Finset B33).filter P) ≤ 8) := by
  let q₁ : B33 := Multiplicative.ofAdd (1, 0); let q₂ : B33 := Multiplicative.ofAdd (0, 1)
  let q₃ : B33 := Multiplicative.ofAdd (1, 1); let q₄ : B33 := Multiplicative.ofAdd (1, 2)
  let L : List B33 := [1, q₁, q₁⁻¹, q₂, q₂⁻¹, q₃, q₃⁻¹, q₄, q₄⁻¹]
  have hnd : L.Nodup := by decide
  have huniv : L.toFinset = (univ : Finset B33) := by decide
  have hcard : #((univ : Finset B33).filter P) =
      (if P 1 then 1 else 0) + 2 * ((if P q₁ then 1 else 0) + (if P q₂ then 1 else 0) +
        (if P q₃ then 1 else 0) + (if P q₄ then 1 else 0)) := by
    have hfilt : L.toFinset.filter P = (L.filter fun x ↦ decide (P x)).toFinset := by
      ext x; simp
    rw [← huniv, hfilt, List.toFinset_card_of_nodup (hnd.filter _)]
    simp only [L, List.filter_cons, List.filter_nil, decide_eq_true_eq, hinv]
    by_cases h0 : P 1 <;> by_cases h1 : P q₁ <;> by_cases h2 : P q₂ <;>
      by_cases h3 : P q₃ <;> by_cases h4 : P q₄ <;> simp [h0, h1, h2, h3, h4]
  refine ⟨by rw [hcard]; by_cases h0 : P 1 <;> simp [h0], fun hn0 ↦ ?_⟩
  rw [hcard, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, zero_add]
  refine ⟨⟨_, two_mul _⟩, ?_⟩
  by_cases h1 : P q₁ <;> by_cases h2 : P q₂ <;>
    by_cases h3 : P q₃ <;> by_cases h4 : P q₄ <;> simp [h1, h2, h3, h4]

/-- **Genuinely nonabelian property of `(144, 52, 16, 20)` partial difference sets**: no finite
abelian group contains a regular `(144, 52, 16, 20)` partial difference set. -/
theorem not_isRegularMulPDS_144_52_16_20_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) : ¬ D.IsRegularMulPDS 144 52 16 20 := by
  intro hD
  have hcardG : Fintype.card G = 144 := hD.isMulPartialDifferenceSet.card_group
  let _ : Fintype (expSubgroup G 16) := Fintype.ofFinite _
  let _ : Fintype (expSubgroup G 9) := Fintype.ofFinite _
  obtain ⟨hcard16, hcard9⟩ := card_expSubgroup_16_and_9 hcardG
  let e169 := sylow169MulEquiv hcardG
  let E₁ : Finset (expSubgroup G 16 × expSubgroup G 9) := D.map e169.symm.toEmbedding
  have hE₁ : E₁.IsRegularMulPDS 144 52 16 20 := (e169.symm.isRegularMulPDS_map_iff).mpr hD
  have ha16 : ∀ a : expSubgroup G 16, a ^ 16 = 1 := fun a ↦ Subtype.ext a.2
  have hb9 : ∀ b : expSubgroup G 9, b ^ 9 = 1 := fun b ↦ Subtype.ext b.2
  have hb3 : ∀ b : expSubgroup G 9, b ^ 3 = 1 :=
    forall_pow_three_eq_one_of_prod_pds hcard16 ha16 hcard9 hb9 hE₁
  obtain ⟨isoB⟩ := nonempty_mulEquiv_zmod3_prod hcard9 hb3
  let isoAB : expSubgroup G 16 × B33 ≃* expSubgroup G 16 × expSubgroup G 9 :=
    MulEquiv.prodCongr (MulEquiv.refl _) isoB
  let E : Finset (expSubgroup G 16 × B33) := E₁.map isoAB.symm.toEmbedding
  have hE : E.IsRegularMulPDS 144 52 16 20 := (isoAB.symm.isRegularMulPDS_map_iff).mpr hE₁
  have hb9_B33 : ∀ q : B33, q ^ 9 = 1 := by decide
  obtain ⟨hinvB, _⟩ := prod_mem_inv_and_pow_four ha16 hb9_B33 hE
  have hr1_eq4 : #(E.filter fun p ↦ p.2 = 1) = 4 :=
    card_fiber_snd_one_eq_four hcard16 hE hinvB
  let A := expSubgroup G 16
  let c : A → ℕ := fun a ↦ #(E.filter fun p ↦ p.1 = a)
  have hc_eq_filter :
      ∀ a : A, c a = #((univ : Finset B33).filter fun q ↦ (a, q) ∈ E) := fun a ↦ by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨a', q⟩ hp; rw [mem_filter] at hp
      exact mem_filter.mpr ⟨mem_univ q, hp.2 ▸ hp.1⟩
    · rintro ⟨a₁, q₁⟩ hp₁ ⟨a₂, q₂⟩ hp₂ (rfl : q₁ = q₂)
      rw [mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) rfl
    · intro q hq; rw [mem_filter] at hq
      exact ⟨(a, q), mem_filter.mpr ⟨hq.2, rfl⟩, rfl⟩
  have hc1_par : Even (c 1) ∧ c 1 ≤ 8 := by
    rw [hc_eq_filter 1]
    exact (b33_parity_card_filter (P := fun q ↦ ((1 : A), q) ∈ E) (hinvB 1)).2 hE.one_notMem
  have hc_odd_imp : ∀ a : A, c a = 3 → (a, (1 : B33)) ∈ E := fun a hca ↦ by
    rw [hc_eq_filter a] at hca
    exact ((b33_parity_card_filter (P := fun q ↦ (a, q) ∈ E) (hinvB a)).1).mp (by omega)
  have hsum_c : ∑ a : A, c a = 52 := by
    have hpart := card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := (univ : Finset A))
      (fun _ _ ↦ mem_univ _)
    simpa [c, hE.isMulPartialDifferenceSet.card] using hpart.symm
  have hsum_c_sq := hE.sum_sq_card_fiber_eq (MonoidHom.fst A B33)
  change ∑ a : A, (c a) ^ 2 = 52 + 16 * c 1 +
      20 * (#((univ : Finset (A × B33)).filter fun p ↦ p.1 = 1) - 1 - c 1) at hsum_c_sq
  have hcardB33 : Fintype.card B33 = 9 := by decide
  rw [card_univ_filter_fst_eq, hcardB33] at hsum_c_sq
  let S' : Finset A := (univ : Finset A).erase 1
  have hsplit1 : c 1 + ∑ a ∈ S', c a = 52 :=
    (add_sum_erase (univ : Finset A) c (mem_univ 1)).trans hsum_c
  have hsplit2 : (c 1) ^ 2 + ∑ a ∈ S', (c a) ^ 2 = 52 + 16 * c 1 + 20 * (8 - c 1) :=
    (add_sum_erase (univ : Finset A) (fun a ↦ (c a) ^ 2) (mem_univ 1)).trans hsum_c_sq
  have hdvd_a : ∀ a ∈ S', 3 ∣ c a := fun a ha ↦
    dvd_three_card_fiber_fst_of_ne_one ha16 hE (mem_erase.mp ha).1
  have hdvd_sum : 3 ∣ ∑ a ∈ S', c a := Finset.dvd_sum hdvd_a
  rcases hc1_par with ⟨⟨k₀, hk₀⟩, hc1_le8⟩
  have hc1_eq4 : c 1 = 4 := by omega
  have hsumS1 : ∑ a ∈ S', c a = 48 := by omega
  have hsumS2 : ∑ a ∈ S', (c a) ^ 2 = 180 := by rw [hc1_eq4] at hsplit2; omega
  have hpt_ineq : ∀ a ∈ S',
      6 * (c a : ℤ) - (c a : ℤ) ^ 2 ≤ 9 * (if c a = 3 then (1 : ℤ) else 0) := fun a ha ↦ by
    rcases hdvd_a a ha with ⟨m, hm⟩; rw [hm]
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : 3 * m ≠ 3)]; push_cast
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num
      · have : 2 ≤ m := by omega
        nlinarith
  have hsum_ineq := Finset.sum_le_sum hpt_ineq
  have hlhs : ∑ a ∈ S', (6 * (c a : ℤ) - (c a : ℤ) ^ 2) = 108 := by
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hsumS1]
    have hsq_cast : ∑ a ∈ S', (c a : ℤ) ^ 2 = ((∑ a ∈ S', (c a) ^ 2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hsq_cast, hsumS2]; norm_num
  have hrhs : ∑ a ∈ S', 9 * (if c a = 3 then (1 : ℤ) else 0) =
      9 * (#(S'.filter fun a ↦ c a = 3) : ℤ) := by rw [← mul_sum, sum_boole]
  rw [hlhs, hrhs] at hsum_ineq
  have hge12 : 12 ≤ #(S'.filter fun a ↦ c a = 3) := by omega
  have hle_r1 : #(S'.filter fun a ↦ c a = 3) ≤ #(E.filter fun p ↦ p.2 = 1) := by
    refine Finset.card_le_card_of_injOn (fun a ↦ (a, (1 : B33)))
      (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    rw [mem_coe, mem_filter] at ha ⊢
    exact ⟨hc_odd_imp a ha.2, rfl⟩
  omega

/-- Additive counterpart: no finite additive abelian group admits a regular
`(144, 52, 16, 20)`-partial difference set. -/
theorem not_isRegularPDS_144_52_16_20_of_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) : ¬ D.IsRegularPDS 144 52 16 20 :=
  fun hD ↦ not_isRegularMulPDS_144_52_16_20_of_commGroup
    (D.map Multiplicative.ofAdd.toEmbedding) (Finset.isRegularMulPDS_map_ofAdd_iff.mpr hD)

end Papers.arxiv_2406_09550
