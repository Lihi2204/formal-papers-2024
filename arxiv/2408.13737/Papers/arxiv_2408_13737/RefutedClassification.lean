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

public import Papers.arxiv_2408_13737.RefutedProp3

import PaperLib.NumberTheory.Cyclotomic.SineProduct

/-!
# Refutation of Non-Prime-Power Vanishing and Transcendence Classifications

This module formalizes the refutations of the non-prime-power vanishing and transcendence
classifications (and the complementary remark) in Chatterjee and Dhillon (`arXiv:2408.13737`).
All declarations lie strictly inside `namespace Papers.arxiv_2408_13737` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `thm1_witness_84`, `thm1_witness_204`, `thm1_refuted`: counterexample witnesses at `q = 84` and
  `q = 204` refuting the non-prime-power vanishing equivalence under both `IsConstOnUnits` and the
  half-interval piecewise formula.
- `cor1_witness_84`, `cor1_witness_204`, `cor1_literal_nonconst_witness_12`, `cor1_refuted`:
  witnesses at `q = 84, 204` and `1_{units}` at `q = 12`, refuting all four combinations of the
  transcendence equivalence (with and without `IsAlgebraicValued`, and both for `¬ IsConstOnUnits`
  and for literal non-constancy `¬ (∃ c, ∀ x, Φ x = c)`).
- `remark_main499_refuted_literal`: refutation at `q = 3` proving `¬ SatisfiesPeiFengProp3 3` and
  `L'(0, Φ) = 0 → Φ = 0`, thereby refuting universal non-constant vanishing in all three variants
  (with `IsAlgebraicValued` and `¬ IsConstOnUnits`, without `IsAlgebraicValued` and with
  `¬ IsConstOnUnits`, and without `IsAlgebraicValued` and with literal non-constancy).
- `remark_main499_refuted_composite_algebraicValued`: composite algebraic-valued refutation at
  `q = 21` (`¬ SatisfiesPeiFengProp3 21`, yet `L'(0, Φ) = 0 → IsConstOnUnits Φ`).

## Source correspondence

- **Theorem 1.2 (`\label{THM1}`, `main.tex:246-255`)**: non-prime-power characterization of
  `L'(0, f) = 0` under the Pei–Feng conditions (`IsConstOnUnits` and half-interval piecewise
  display).
- **Corollary 1.3 (`main.tex:257-259`)**: claimed equivalence between transcendence of `L'(0, f)`
  and non-constancy of `f`.
- **Remark 3.1 (`main.tex:498-500`)**: claim that every `q` failing the Pei–Feng conditions admits
  infinitely many non-constant even Dirichlet-type functions with `L'(0, f) = 0`.

## Formalization Notes

- **Theorem 1.2 (`\label{THM1}`, `main.tex:246-255`)**: false at `q = 84` and `q = 204`, where
  induced even quadratic characters are algebraic-valued Dirichlet-type and non-constant on units
  with `L'(0, Φ) = 0`. Moreover, the piecewise display (`main.tex:249-254`) omits `q/2 < a < q`,
  violating evenness whenever `q ≥ 3` and `c ≠ 0`.
- **Corollary 1.3 (`main.tex:257-259`)**: fails via `q = 84, 204` and also literally at `q = 12`
  via `1_{units}` (which is non-constant since `1_{units}(0) = 0 ≠ 1 = 1_{units}(1)`, yet
  `L'(0, 1_{units}) = 0`).
- **Remark 3.1 (`main.tex:498-500`)**: fails literally at prime `q = 3` (forcing `Φ = 0` whenever
  `L'(0, Φ) = 0`) and fails for composite algebraic-valued functions at `q = 21` (forcing
  `IsConstOnUnits Φ` whenever `L'(0, Φ) = 0`).
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Helpers -/

private lemma not_isPrimePow_of_mul_coprime (a b : ℕ) {q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) (hab : a * b = q) : ¬ IsPrimePow q := by
  rintro ⟨p, k, hp_prime, _, hpk⟩; have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hdvd : ∀ c : ℕ, 1 < c → c ∣ p ^ k → p ∣ c := fun c hc hcp ↦ by
    rcases (Nat.dvd_prime_pow hp).mp hcp with ⟨_ | i, _, hi⟩
    · simp at hi; omega
    · exact hi ▸ dvd_pow_self p (Nat.succ_ne_zero i)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
    (hdvd a ha ⟨b, by rw [hab, hpk]⟩) (hdvd b hb ⟨a, by rw [mul_comm, hab, hpk]⟩))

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

private lemma not_literal_piecewise_of_even_nonconst {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {Φ : ZMod q → ℂ} (heven : Φ.Even) (hdir : IsDirichletType Φ) (hnc : ¬ IsConstOnUnits Φ) :
    ¬ (∃ c : ℂ, IsAlgebraic ℚ c ∧
      ∀ a ∈ Finset.Icc (1 : ℕ) q,
        Φ a = if a.Coprime q ∧ 1 ≤ a ∧ a ≤ q / 2 then c else 0) := by
  rintro ⟨c, _, hc⟩; apply hnc; rw [isConstOnUnits_iff_dirichletType_piecewise hdir]
  have h1 := hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hqm1 := hc (q - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp only [Nat.coprime_one_left_eq_true, le_refl, show 1 ≤ q / 2 by omega, and_self,
    ↓reduceIte, Nat.cast_one] at h1
  simp only [show ¬ q - 1 ≤ q / 2 by omega, and_false, ↓reduceIte] at hqm1
  have hev1 : Φ ((q - 1 : ℕ) : ZMod q) = Φ 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one, heven 1]
  have hc0 : c = 0 := by rw [← h1, ← hev1, hqm1]
  refine ⟨0, fun a ↦ ?_⟩
  split_ifs with hcop
  · by_cases ha0 : a % q = 0
    · rw [← ZMod.natCast_mod a q, ha0, Nat.cast_zero, hdir.apply_zero (by omega)]
    · rw [← ZMod.natCast_mod a q, hc (a % q)
        (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, (Nat.mod_lt a (by omega)).le⟩), hc0]
      split_ifs <;> rfl
  · exact hdir.apply_eq_zero_of_not_coprime hcop

private lemma thm1_witness_of_intChar {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q)
    (hpf : SatisfiesPeiFengProp3 q) (h5cop : Nat.Coprime 5 q)
    (hw : ∃ χ : DirichletCharacter ℤ q, χ.Even ∧ χ ≠ 1 ∧ χ 5 = -1 ∧
      deriv (ZMod.LFunction (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ))) 0 = 0) :
    1 ≤ q ∧ ¬ IsPrimePow q ∧ SatisfiesPeiFengProp3 q ∧
      ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
        deriv (ZMod.LFunction Φ) 0 = 0 ∧ ¬ IsConstOnUnits Φ ∧
        ¬ (∃ c : ℂ, IsAlgebraic ℚ c ∧
          ∀ a ∈ Finset.Icc (1 : ℕ) q,
            Φ a = if a.Coprime q ∧ 1 ≤ a ∧ a ≤ q / 2 then c else 0) := by
  obtain ⟨χ, hχ_even, _, hχ5, hder⟩ := hw
  let Φ : ZMod q → ℂ := fun x ↦ ((χ x : ℤ) : ℂ)
  have hev : Φ.Even := fun x ↦ by
    dsimp only [Φ]; rw [← neg_one_mul x, map_mul, hχ_even, one_mul]
  have hdir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
    dsimp only [Φ]; rw [χ.map_nonunit hx, Int.cast_zero]
  have halg : IsAlgebraicValued Φ := isAlgebraicValued_iff.mpr fun _ ↦ isAlgebraic_intCast _
  have hnc : ¬ IsConstOnUnits Φ := by
    intro hc_units
    obtain ⟨c, hc⟩ := isConstOnUnits_iff.mp hc_units
    have h1 := hc 1 isUnit_one
    have h5 := hc 5 ((ZMod.isUnit_iff_coprime 5 q).mpr h5cop)
    dsimp only [Φ] at h1 h5
    rw [map_one, Int.cast_one] at h1
    rw [hχ5, Int.cast_neg, Int.cast_one, ← h1] at h5
    norm_num at h5
  exact ⟨by omega, hnp, hpf, Φ, hev, hdir, halg, hder, hnc,
    not_literal_piecewise_of_even_nonconst hq hev hdir hnc⟩

/-! ### 2. Refutation of Non-Prime-Power Vanishing and Transcendence Classifications -/

/-- Counterexample witness at `q = 84` refuting the non-prime-power vanishing classification under
Pei–Feng's conditions (`IsConstOnUnits` and the half-interval piecewise formula). -/
theorem thm1_witness_84 :
    1 ≤ 84 ∧ ¬ IsPrimePow 84 ∧ SatisfiesPeiFengProp3 84 ∧
      ∃ Φ : ZMod 84 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
        deriv (ZMod.LFunction Φ) 0 = 0 ∧ ¬ IsConstOnUnits Φ ∧
        ¬ (∃ c : ℂ, IsAlgebraic ℚ c ∧
          ∀ a ∈ Finset.Icc (1 : ℕ) 84,
            Φ a = if a.Coprime 84 ∧ 1 ≤ a ∧ a ≤ 84 / 2 then c else 0) :=
  thm1_witness_of_intChar (by omega)
    (not_isPrimePow_of_mul_coprime 3 28 (by omega) (by omega) (by decide) (by norm_num))
    satisfiesPeiFengProp3_84 (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 84) (by omega)
      (Or.inr ⟨by decide, by decide, by decide⟩))

/-- Counterexample witness at `q = 204` refuting the non-prime-power vanishing classification under
Pei–Feng's conditions (`IsConstOnUnits` and the half-interval piecewise formula). -/
theorem thm1_witness_204 :
    1 ≤ 204 ∧ ¬ IsPrimePow 204 ∧ SatisfiesPeiFengProp3 204 ∧
      ∃ Φ : ZMod 204 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
        deriv (ZMod.LFunction Φ) 0 = 0 ∧ ¬ IsConstOnUnits Φ ∧
        ¬ (∃ c : ℂ, IsAlgebraic ℚ c ∧
          ∀ a ∈ Finset.Icc (1 : ℕ) 204,
            Φ a = if a.Coprime 204 ∧ 1 ≤ a ∧ a ≤ 204 / 2 then c else 0) :=
  thm1_witness_of_intChar (by omega)
    (not_isPrimePow_of_mul_coprime 4 51 (by omega) (by omega) (by decide) (by norm_num))
    satisfiesPeiFengProp3_204 (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 204) (by omega)
      (Or.inl ⟨by decide, by decide, by decide⟩))

/-- Refutation of the non-prime-power vanishing classification under Pei–Feng's conditions, both
under `IsConstOnUnits` and under the half-interval piecewise formula. -/
theorem thm1_refuted :
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        (deriv (ZMod.LFunction Φ) 0 = 0 ↔ IsConstOnUnits Φ)) ∧
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        (deriv (ZMod.LFunction Φ) 0 = 0 ↔
          ∃ c : ℂ, IsAlgebraic ℚ c ∧
            ∀ a ∈ Finset.Icc (1 : ℕ) q,
              Φ a = if a.Coprime q ∧ 1 ≤ a ∧ a ≤ q / 2 then c else 0)) := by
  obtain ⟨hq1, hnp, hpf, Φ, hev, hdir, halg, hder, hnc, hnpw⟩ := thm1_witness_84
  exact ⟨fun hall ↦ hnc ((hall 84 hq1 hnp hpf Φ hev hdir halg).mp hder),
    fun hall ↦ hnpw ((hall 84 hq1 hnp hpf Φ hev hdir halg).mp hder)⟩

private lemma cor1_witness_of_thm1 {q : ℕ} [NeZero q]
    (hw : 1 ≤ q ∧ ¬ IsPrimePow q ∧ SatisfiesPeiFengProp3 q ∧
      ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
        deriv (ZMod.LFunction Φ) 0 = 0 ∧ ¬ IsConstOnUnits Φ ∧
        ¬ (∃ c : ℂ, IsAlgebraic ℚ c ∧
          ∀ a ∈ Finset.Icc (1 : ℕ) q,
            Φ a = if a.Coprime q ∧ 1 ≤ a ∧ a ≤ q / 2 then c else 0)) :
    ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
      ¬ IsConstOnUnits Φ ∧ ¬ (∃ c : ℂ, ∀ x : ZMod q, Φ x = c) ∧
      ¬ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
  obtain ⟨_, _, _, Φ, hev, hdir, halg, hder, hnc, _⟩ := hw
  exact ⟨Φ, hev, hdir, halg, hnc, fun ⟨c, hc⟩ ↦ hnc (isConstOnUnits_iff.mpr ⟨c, fun x _ ↦ hc x⟩),
    by rw [hder]; exact fun htr ↦ htr isAlgebraic_zero⟩

/-- Witness at `q = 84`: an even Dirichlet-type algebraic-valued function that is non-constant on
units (and literally non-constant) whose `L'(0, Φ)` is not transcendental. -/
theorem cor1_witness_84 :
    ∃ Φ : ZMod 84 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
      ¬ IsConstOnUnits Φ ∧ ¬ (∃ c : ℂ, ∀ x : ZMod 84, Φ x = c) ∧
      ¬ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) :=
  cor1_witness_of_thm1 thm1_witness_84

/-- Witness at `q = 204`: an even Dirichlet-type algebraic-valued function that is non-constant on
units (and literally non-constant) whose `L'(0, Φ)` is not transcendental. -/
theorem cor1_witness_204 :
    ∃ Φ : ZMod 204 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
      ¬ IsConstOnUnits Φ ∧ ¬ (∃ c : ℂ, ∀ x : ZMod 204, Φ x = c) ∧
      ¬ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) :=
  cor1_witness_of_thm1 thm1_witness_204

/-- Literal non-constancy witness at `q = 12`: `1_{units}` is even, Dirichlet-type,
algebraic-valued, and non-constant on `ZMod 12`, yet `L'(0, 1_{units}) = 0`. -/
theorem cor1_literal_nonconst_witness_12 :
    1 ≤ 12 ∧ ¬ IsPrimePow 12 ∧ SatisfiesPeiFengProp3 12 ∧
      ∃ Φ : ZMod 12 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
        ¬ (∃ c : ℂ, ∀ x : ZMod 12, Φ x = c) ∧
        ¬ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
  have hpf12 : SatisfiesPeiFengProp3 12 := by
    rw [satisfiesPeiFengProp3_iff, peiFengCondI_iff]
    exact Or.inl ⟨3, 1, by decide, by decide, le_rfl, by norm_num, Or.inl
      (isPrim_of_ord 2 (3 ^ 1) 2 (by omega) (by decide) (by decide) (by decide) (by decide))⟩
  let Φ : ZMod 12 → ℂ := ((1 : DirichletCharacter ℂ 12) : ZMod 12 → ℂ)
  refine ⟨by omega,
    not_isPrimePow_of_mul_coprime 3 4 (by omega) (by omega) (by decide) (by norm_num),
    hpf12, Φ, DirichletCharacter.even_one.to_fun, IsDirichletType.of_dirichletCharacter 1,
    isAlgebraicValued_iff.mpr fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx : IsUnit x
    · rw [show Φ x = 1 from MulChar.one_apply hx]; exact isAlgebraic_one
    · rw [show Φ x = 0 from (1 : DirichletCharacter ℂ 12).map_nonunit hx]; exact isAlgebraic_zero
  · rintro ⟨c, hc⟩
    have h0 : (0 : ℂ) = c := ((1 : DirichletCharacter ℂ 12).map_zero' (by decide)).symm.trans (hc 0)
    have h1 : (1 : ℂ) = c := (map_one (1 : DirichletCharacter ℂ 12)).symm.trans (hc 1)
    exact one_ne_zero (h1.trans h0.symm)
  · have hpf2 : 2 ≤ (12 : ℕ).primeFactors.card := by
      have hsub : ({2, 3} : Finset ℕ) ⊆ (12 : ℕ).primeFactors := fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;>
          exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
    rw [show deriv (ZMod.LFunction Φ) 0 = 0 from
      DirichletCharacter.deriv_LFunction_zero_trivChar_of_two_le_primeFactors hpf2]
    exact fun htr ↦ htr isAlgebraic_zero

/-- Refutation of the non-prime-power transcendence equivalence under Pei–Feng's conditions, both
with and without `IsAlgebraicValued`, and both for `¬ IsConstOnUnits Φ` and for literal
non-constancy `¬ (∃ c, ∀ x, Φ x = c)`. -/
theorem cor1_refuted :
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ)) ∧
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔
          ¬ (∃ c : ℂ, ∀ x : ZMod q, Φ x = c))) ∧
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ →
        (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ)) ∧
    (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ IsPrimePow q → SatisfiesPeiFengProp3 q →
      ∀ Φ : ZMod q → ℂ, Φ.Even → IsDirichletType Φ →
        (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔
          ¬ (∃ c : ℂ, ∀ x : ZMod q, Φ x = c))) := by
  obtain ⟨Φ, hev, hdir, halg, hnc, hnl, hntr⟩ := cor1_witness_84
  have hnp84 : ¬ IsPrimePow 84 :=
    not_isPrimePow_of_mul_coprime 3 28 (by omega) (by omega) (by decide) (by norm_num)
  exact ⟨fun hall ↦
      hntr ((hall 84 (by omega) hnp84 satisfiesPeiFengProp3_84 Φ hev hdir halg).mpr hnc),
    fun hall ↦
      hntr ((hall 84 (by omega) hnp84 satisfiesPeiFengProp3_84 Φ hev hdir halg).mpr hnl),
    fun hall ↦
      hntr ((hall 84 (by omega) hnp84 satisfiesPeiFengProp3_84 Φ hev hdir).mpr hnc),
    fun hall ↦
      hntr ((hall 84 (by omega) hnp84 satisfiesPeiFengProp3_84 Φ hev hdir).mpr hnl)⟩

/-! ### 3. Refutation of Vanishing Outside the Pei–Feng Conditions -/

/-- Refutation at prime modulus `q = 3`: `¬ SatisfiesPeiFengProp3 3`, yet every even
Dirichlet-type `Φ : ZMod 3 → ℂ` with `L'(0, Φ) = 0` is identically zero, refuting universal
non-constant vanishing with or without `IsAlgebraicValued` and under either non-constancy notion.
-/
theorem remark_main499_refuted_literal :
    ¬ SatisfiesPeiFengProp3 3 ∧
      (∀ Φ : ZMod 3 → ℂ, Φ.Even → IsDirichletType Φ → deriv (ZMod.LFunction Φ) 0 = 0 → Φ = 0) ∧
      (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ SatisfiesPeiFengProp3 q →
        ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
          ¬ IsConstOnUnits Φ ∧ deriv (ZMod.LFunction Φ) 0 = 0) ∧
      (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ SatisfiesPeiFengProp3 q →
        ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧
          ¬ IsConstOnUnits Φ ∧ deriv (ZMod.LFunction Φ) 0 = 0) ∧
      (¬ ∀ (q : ℕ) [NeZero q], 1 ≤ q → ¬ SatisfiesPeiFengProp3 q →
        ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧
          ¬ (∃ c : ℂ, ∀ x : ZMod q, Φ x = c) ∧ deriv (ZMod.LFunction Φ) 0 = 0) := by
  have hnot3 : ¬ SatisfiesPeiFengProp3 3 := by
    have hI_II_IV := not_peiFengCondI_II_IV_of_not_dvd_four (by decide : ¬ 4 ∣ 3)
    rw [satisfiesPeiFengProp3_iff]; rintro (hI | hII | hIII | hIV | hV)
    · exact hI_II_IV.1 hI
    · exact hI_II_IV.2.1 hII
    · rw [peiFengCondIII_iff] at hIII
      rcases hIII with ⟨p₁, p₂, α₁, α₂, hp₁, _, hp₂, _, _, hα₁, hα₂, hm, _⟩
      have h1 : 3 ≤ p₁ := by have := hp₁.two_le; omega
      have h2 : 3 ≤ p₂ := by have := hp₂.two_le; omega
      have h9 : 9 ≤ p₁ ^ α₁ * p₂ ^ α₂ := le_trans (by norm_num) (Nat.mul_le_mul
        (h1.trans (Nat.le_self_pow (by omega) p₁)) (h2.trans (Nat.le_self_pow (by omega) p₂)))
      rw [← hm] at h9; omega
    · exact hI_II_IV.2.2 hIV
    · rw [peiFengCondV_iff] at hV
      rcases hV with ⟨p₁, p₂, p₃, α₁, α₂, α₃, hp₁, _, hp₂, _, hp₃, _, _, _, _,
        hα₁, hα₂, hα₃, hm, _⟩
      have h1 : 3 ≤ p₁ := by have := hp₁.two_le; omega
      have h2 : 3 ≤ p₂ := by have := hp₂.two_le; omega
      have h3 : 3 ≤ p₃ := by have := hp₃.two_le; omega
      have h27 : 27 ≤ p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ := le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (h1.trans (Nat.le_self_pow (by omega) p₁))
          (h2.trans (Nat.le_self_pow (by omega) p₂))) (h3.trans (Nat.le_self_pow (by omega) p₃)))
      rw [← hm] at h27; omega
  have hall3 : ∀ Φ : ZMod 3 → ℂ, Φ.Even → IsDirichletType Φ →
      deriv (ZMod.LFunction Φ) 0 = 0 → Φ = 0 := by
    intro Φ heven hdir hder
    have h8eq9 := eq_8eq9_q_ge_three (q := 3) (by omega) heven hdir
    have hhalf3 : halfCoprimeSet 3 = {1} := by rw [halfCoprimeSet_def]; decide
    rw [hder, hhalf3, Finset.sum_singleton] at h8eq9
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h8eq9
    have hmul : Φ 1 * (Real.log (2 * Real.sin (Real.pi / 3)) : ℂ) = 0 := by
      simpa using neg_eq_zero.mp h8eq9.symm
    have hsin_gt : (1 : ℝ) / 2 < Real.sin (Real.pi / 3) := by
      have hsin := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3)
      rwa [Real.sin_pi_div_six] at hsin
    have hlog_ne : (Real.log (2 * Real.sin (Real.pi / 3)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    have hΦ1 : Φ 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hlog_ne
    have hΦ2 : Φ 2 = 0 := by rw [show (2 : ZMod 3) = -1 by decide, heven 1, hΦ1]
    have hΦ0 : Φ 0 = 0 := hdir.apply_zero (by decide)
    ext x; fin_cases x <;> assumption
  refine ⟨hnot3, hall3, fun hall ↦ ?_, fun hall ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨Φ, hev, hdir, _, hnc, hder⟩ := hall 3 (by omega) hnot3
    exact hnc (isConstOnUnits_iff.mpr ⟨0, fun x _ ↦ by rw [hall3 Φ hev hdir hder]; rfl⟩)
  · obtain ⟨Φ, hev, hdir, hnc, hder⟩ := hall 3 (by omega) hnot3
    exact hnc (isConstOnUnits_iff.mpr ⟨0, fun x _ ↦ by rw [hall3 Φ hev hdir hder]; rfl⟩)
  · obtain ⟨Φ, hev, hdir, hnl, hder⟩ := hall 3 (by omega) hnot3
    exact hnl ⟨0, fun x ↦ by rw [hall3 Φ hev hdir hder]; rfl⟩

/-- Composite algebraic-valued refutation at `q = 21`: `1 < 21`, `¬ (21).Prime`, `21 % 4 ≠ 2`,
and `¬ SatisfiesPeiFengProp3 21`, yet every even Dirichlet-type algebraic-valued `Φ : ZMod 21 → ℂ`
with `L'(0, Φ) = 0` satisfies `IsConstOnUnits Φ`. -/
theorem remark_main499_refuted_composite_algebraicValued :
    (1 < 21 ∧ ¬ Nat.Prime 21 ∧ 21 % 4 ≠ 2 ∧ ¬ IsPrimePow 21 ∧ ¬ SatisfiesPeiFengProp3 21) ∧
      (∀ Φ : ZMod 21 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        deriv (ZMod.LFunction Φ) 0 = 0 → IsConstOnUnits Φ) ∧
      (¬ ∀ (q : ℕ) [NeZero q], 1 < q → ¬ q.Prime → q % 4 ≠ 2 → ¬ SatisfiesPeiFengProp3 q →
        ∃ Φ : ZMod q → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
          ¬ IsConstOnUnits Φ ∧ deriv (ZMod.LFunction Φ) 0 = 0) := by
  have hnp21 : ¬ IsPrimePow 21 :=
    not_isPrimePow_of_mul_coprime 3 7 (by omega) (by omega) (by decide) (by norm_num)
  have h21 := thm1_valid_moduli.2.2
  refine ⟨⟨by omega, by decide, by omega, hnp21, not_satisfiesPeiFengProp3_21⟩,
    fun Φ hev hdir halg hder ↦ (h21 Φ hev hdir halg).1.mp hder, fun hall ↦ ?_⟩
  obtain ⟨Φ, hev, hdir, halg, hnc, hder⟩ :=
    hall 21 (by omega) (by decide) (by omega) not_satisfiesPeiFengProp3_21
  exact hnc ((h21 Φ hev hdir halg).1.mp hder)

end Papers.arxiv_2408_13737
