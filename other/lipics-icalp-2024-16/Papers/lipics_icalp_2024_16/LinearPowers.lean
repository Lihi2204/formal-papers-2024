module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_icalp_2024_16.Preliminaries
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity of Powers of Linear and Affine Forms

This module formalizes Observations 22, 23, and 24 from Baraskar, Dewan, Saha, and Sinha
(ICALP 2024, `lipics-icalp-2024-16`):

* Exact sparsity of `ℓ ^ d` in characteristic `0` and prime characteristic `p`
  (`sparsity_linearForm_pow_charZero`, `sparsity_linearForm_pow_charP`).
* Two-variable and three-variable sparsity bounds (`sparsity_linearForm_pow_two_vars`,
  `sparsity_linearForm_pow_ge_two_vars`, `sparsity_linearForm_pow_ge_three_vars_charZero`,
  `pow_three_le_sq_sparsity_linearForm_pow_three_vars`).
* Homogenization and lower bounds for powers of affine forms `(ℓ + c₀) ^ d`
  (`sparsity_affineForm_pow_eq_homogenized`, `sparsity_affineForm_pow_ge_succ`,
  `sparsity_affineForm_pow_ge_d_add_one`, `pow_three_le_sq_sparsity_affineForm_pow_two_vars`).
-/

public section

namespace Papers.lipics_icalp_2024_16

open MvPolynomial

/-- Condition under which powers `ℓ ^ d` achieve full binomial sparsity over `F`:
`char(F) = 0`, or `char(F) = p > d`, or `char(F) = p` and `d = p ^ k - 1`. -/
@[expose] def FullSparsityDeg (F : Type*) [Field F] (d : ℕ) : Prop :=
  ringChar F = 0 ∨ d < ringChar F ∨ ∃ k : ℕ, d = ringChar F ^ k - 1

section Observations22To24

variable {σ F : Type*} [Field F]

/-- Helper: cardinality of `Finset.piAntidiag S d` for nonempty `S` is
`Nat.choose (d + S.card - 1) (S.card - 1)`. -/
private theorem card_piAntidiag_eq_choose [DecidableEq σ] {S : Finset σ} (hS : S.Nonempty) (d : ℕ) :
    (Finset.piAntidiag S d).card = Nat.choose (d + S.card - 1) (S.card - 1) := by
  induction S using Finset.induction_on generalizing d with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hcons : insert a s = s.cons a ha := (Finset.cons_eq_insert a s ha).symm
      rw [hcons, Finset.piAntidiag_cons, Finset.card_disjiUnion]
      simp only [Finset.card_map, Finset.card_cons]
      have hsum : ∑ x ∈ Finset.antidiagonal d, (Finset.piAntidiag s x.2).card =
          ∑ k ∈ Finset.range (d + 1), Nat.choose (k + s.card - 1) (s.card - 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ y ↦ (Finset.piAntidiag s y).card)]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hsub : d - (d + 1 - 1 - k) = k := by omega
        rw [hsub, ih hs k]
      rw [hsum]
      have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs
      have hre : ∑ k ∈ Finset.range (d + 1), Nat.choose (k + s.card - 1) (s.card - 1) =
          ∑ k ∈ Finset.range (d + 1), Nat.choose (k + (s.card - 1)) (s.card - 1) :=
        Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      rw [hre, Nat.sum_range_add_choose]
      congr 1 <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hcard1 : ({a} : Finset σ).piAntidiag d = {fun i ↦ if i = a then d else 0} := by
        ext k
        simp only [Finset.mem_piAntidiag, Finset.sum_singleton, Finset.mem_singleton, funext_iff]
        constructor
        · rintro ⟨hk1, hk2⟩ i
          split_ifs with h
          · subst h; exact hk1
          · by_contra hne
            exact h (hk2 i hne)
        · intro h
          refine ⟨by simpa using h a, fun i hne ↦ ?_⟩
          by_contra hia
          have h0 := h i
          simp only [hia, ↓reduceIte] at h0
          exact hne h0
      change (({a} : Finset σ).piAntidiag d).card =
        (d + ({a} : Finset σ).card - 1).choose (({a} : Finset σ).card - 1)
      rw [hcard1, Finset.card_singleton]
      simp

/-- Helper: when every multinomial coefficient `(Nat.multinomial S k : F)` for `k ∈ piAntidiag S d`
is nonzero, the sparsity of `(∑ i ∈ S, C (c i) * X i) ^ d` equals `(S.piAntidiag d).card`. -/
private theorem sparsity_sum_C_mul_X_pow_of_multinomial_ne_zero [DecidableEq σ] (S : Finset σ)
    (c : σ → F) (hc : ∀ i ∈ S, c i ≠ 0) (d : ℕ)
    (hmult : ∀ k ∈ Finset.piAntidiag S d, ((Nat.multinomial S k : ℕ) : F) ≠ 0) :
    sparsity ((∑ i ∈ S, C (c i) * X i) ^ d) = (Finset.piAntidiag S d).card := by
  let emb : (k : σ → ℕ) → σ →₀ ℕ := fun k ↦
    ∑ i ∈ S, Finsupp.single i (k i)
  have hsum_apply : ∀ (t : Finset σ) (g : σ → σ →₀ ℕ) (i : σ),
      (∑ j ∈ t, g j) i = ∑ j ∈ t, g j i := by
    intro t g i
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hemb_apply : ∀ (k : σ → ℕ) (i : σ), emb k i = if i ∈ S then k i else 0 := by
    intro k i
    simp [emb, hsum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hemb_inj : Set.InjOn emb (Finset.piAntidiag S d) := by
    intro k₁ hk₁ k₂ hk₂ heq
    funext i
    by_cases hi : i ∈ S
    · have := Finsupp.ext_iff.mp heq i
      simpa [hemb_apply, hi] using this
    · have h1 : k₁ i = 0 := by
        by_contra hne; exact hi ((Finset.mem_piAntidiag.mp hk₁).2 i hne)
      have h2 : k₂ i = 0 := by
        by_contra hne; exact hi ((Finset.mem_piAntidiag.mp hk₂).2 i hne)
      rw [h1, h2]
  have hexp : (∑ i ∈ S, C (c i) * X i) ^ d =
      ∑ k ∈ Finset.piAntidiag S d,
        monomial (emb k) (((Nat.multinomial S k : ℕ) : F) * ∏ i ∈ S, c i ^ k i) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hprod : ∏ i ∈ S, (C (c i) * X i : MvPolynomial σ F) ^ k i =
        monomial (emb k) (∏ i ∈ S, c i ^ k i) := by
      simp only [mul_pow, ← C_pow, Finset.prod_mul_distrib, ← map_prod]
      rw [monomial_eq]
      congr 1
      rw [Finsupp.prod]
      have hsub : (emb k).support ⊆ S := fun i hi ↦ by
        by_contra hni
        have h0 : emb k i = 0 := by simp [hemb_apply, hni]
        exact Finsupp.mem_support_iff.mp hi h0
      rw [Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hemb_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod, ← C_eq_natCast, C_mul_monomial]
  have hsup : ((∑ i ∈ S, C (c i) * X i) ^ d).support = (Finset.piAntidiag S d).image emb := by
    rw [hexp]
    ext m
    simp only [mem_support_iff, coeff_sum, Finset.mem_image]
    constructor
    · intro hne
      obtain ⟨k, hk, hmk⟩ : ∃ k ∈ Finset.piAntidiag S d,
          (monomial (emb k) (((Nat.multinomial S k : ℕ) : F) * ∏ i ∈ S, c i ^ k i)).coeff m ≠
            0 := by
        by_contra hall
        push Not at hall
        exact hne (Finset.sum_eq_zero hall)
      rw [coeff_monomial] at hmk
      split_ifs at hmk with heq
      · exact ⟨k, hk, heq⟩
      · exact absurd rfl hmk
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.sum_eq_single k]
      · rw [coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact mul_ne_zero (hmult k hk)
          (Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hc i hi))
      · intro k' hk' hne
        rw [coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd (hemb_inj hk' hk heq) hne]
      · intro hnk; exact absurd hk hnk
  rw [sparsity_spec]
  rw [hsup, Finset.card_image_of_injOn hemb_inj]

/-- Observation 22 (Characteristic 0): If `char(F) = 0` and `ℓ` is a nonzero linear form in
`m = ℓ.vars.card` variables, then `𝒮(ℓ ^ d) = Nat.choose (d + m - 1) (m - 1)`. -/
theorem sparsity_linearForm_pow_charZero [CharZero F] {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ) (hne : ℓ ≠ 0) (d : ℕ) :
    sparsity (ℓ ^ d) = Nat.choose (d + ℓ.vars.card - 1) (ℓ.vars.card - 1) := by
  classical
  obtain ⟨hsum, hcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  have hS : ℓ.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    exact hne hsum
  conv_lhs => rw [hsum]
  rw [sparsity_sum_C_mul_X_pow_of_multinomial_ne_zero ℓ.vars _ hcoeffs d]
  · exact card_piAntidiag_eq_choose hS d
  · intro k _
    exact Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'

/-- Helper: multiplying a polynomial whose exponents are all `< p` by a polynomial whose
exponents are all multiples of `p` multiplies sparsities. -/
private theorem sparsity_mul_expand_charP (p : ℕ) (hp : 0 < p) {f g : MvPolynomial σ F}
    (hf : ∀ m ∈ f.support, ∀ i, m i < p) :
    sparsity (f * aeval (fun i ↦ X i ^ p) g) = sparsity f * sparsity g := by
  classical
  let φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := aeval fun i ↦ X i ^ p
  have hmon : ∀ (m : σ →₀ ℕ) (a : F), φ (monomial m a) = monomial (p • m) a := by
    intro m a
    rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod]
    have hprod : ∏ i ∈ m.support, φ (X i ^ m i) = ∏ i ∈ (p • m).support, X i ^ (p • m) i := by
      have hsup : (p • m).support = m.support := by
        ext i
        simp [Finsupp.mem_support_iff, hp.ne']
      rw [hsup]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [φ, ← pow_mul]
    rw [hprod, algebraMap_eq, ← Finsupp.prod, ← monomial_eq]
  have hcoeff_phi : ∀ d : σ →₀ ℕ,
      (φ g).coeff d = if ∃ m, p • m =
        d then g.coeff (d.mapRange (· / p) (Nat.zero_div p)) else 0 := by
    intro d
    conv_lhs => rw [g.as_sum, map_sum, coeff_sum]
    split_ifs with hex
    · rcases hex with ⟨m, rfl⟩
      have hdiv : (p • m).mapRange (· / p) (Nat.zero_div p) = m := by
        ext i
        simp [Nat.mul_div_right _ hp]
      rw [hdiv, Finset.sum_eq_single m]
      · simp [hmon, coeff_monomial]
      · intro k _ hkm
        rw [hmon, coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hkm]
        ext i
        have := Finsupp.ext_iff.mp heq i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
        exact Nat.eq_of_mul_eq_mul_left hp this
      · intro hm
        simp [not_not.mp (mem_support_iff.not.mp hm)]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hmon, coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd ⟨k, heq⟩ hex]
  have hsup_phi : (φ g).support = g.support.image (p • ·) := by
    ext d
    simp only [mem_support_iff, Finset.mem_image]
    rw [hcoeff_phi]
    split_ifs with hex
    · rcases hex with ⟨m, rfl⟩
      have hdiv : (p • m).mapRange (· / p) (Nat.zero_div p) = m := by
        ext i
        simp [Nat.mul_div_right _ hp]
      rw [hdiv]
      constructor
      · intro hm; exact ⟨m, hm, rfl⟩
      · rintro ⟨k, hk, heq⟩
        have hkm : k = m := by
          ext i
          have := Finsupp.ext_iff.mp heq i
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
          exact Nat.eq_of_mul_eq_mul_left hp this
        rwa [← hkm]
    · constructor
      · intro h0; exact absurd rfl h0
      · rintro ⟨k, _, rfl⟩; exact absurd ⟨k, rfl⟩ hex
  have hinj : ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support, ∀ m₁' ∈ f.support, ∀ m₂' ∈ g.support,
      m₁ + p • m₂ = m₁' + p • m₂' → m₁ = m₁' ∧ m₂ = m₂' := by
    intro m₁ hm₁ m₂ _ m₁' hm₁' m₂' _ heq
    have h1 : m₁ = m₁' := by
      ext i
      have hi := Finsupp.ext_iff.mp heq i
      simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      have hlt1 := hf m₁ hm₁ i
      have hlt2 := hf m₁' hm₁' i
      have hmod := congrArg (· % p) hi
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hmod
    have h2 : m₂ = m₂' := by
      ext i
      have hi := Finsupp.ext_iff.mp (add_left_cancel (h1 ▸ heq)) i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.eq_of_mul_eq_mul_left hp hi
    exact ⟨h1, h2⟩
  have hsup : (f * φ g).support = (f.support ×ˢ g.support).image (fun q ↦ q.1 + p • q.2) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hd
      have hsub := support_mul f (φ g) hd
      rw [Finset.mem_add] at hsub
      rcases hsub with ⟨m₁, hm₁, e₂, he₂, rfl⟩
      rw [hsup_phi] at he₂
      rcases Finset.mem_image.mp he₂ with ⟨m₂, hm₂, rfl⟩
      exact ⟨m₁, m₂, ⟨hm₁, hm₂⟩, rfl⟩
    · rintro ⟨m₁, m₂, ⟨hm₁, hm₂⟩, rfl⟩
      rw [mem_support_iff, coeff_mul]
      have huniq : ∑ x ∈ Finset.antidiagonal (m₁ + p • m₂), f.coeff x.1 * (φ g).coeff x.2 =
          f.coeff m₁ * (φ g).coeff (p • m₂) := by
        rw [Finset.sum_eq_single_of_mem (m₁, p • m₂) (Finset.mem_antidiagonal.mpr rfl)]
        intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : x.1 ∈ f.support
        · by_cases h2 : x.2 ∈ (φ g).support
          · rw [hsup_phi] at h2
            rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, hkx⟩
            rw [← hkx] at hx
            obtain ⟨rfl, rfl⟩ := hinj x.1 h1 k₂ hk₂ m₁ hm₁ m₂ hm₂ hx
            exfalso; exact hne (Prod.ext rfl hkx.symm)
          · rw [not_not.mp (mem_support_iff.not.mp h2), mul_zero]
        · rw [not_not.mp (mem_support_iff.not.mp h1), zero_mul]
      rw [huniq]
      have hne2 : (φ g).coeff (p • m₂) ≠ 0 := by
        rw [← mem_support_iff, hsup_phi]
        exact Finset.mem_image_of_mem _ hm₂
      exact mul_ne_zero (mem_support_iff.mp hm₁) hne2
  rw [sparsity_spec]
  rw [hsup, Finset.card_image_of_injOn]
  · exact Finset.card_product _ _
  · rintro ⟨m₁, m₂⟩ h1 ⟨m₁', m₂'⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨rfl, rfl⟩ := hinj m₁ h1.1 m₂ h1.2 m₁' h2.1 m₂' h2.2 heq
    rfl

/-- Observation 22 (Characteristic `p`): If `char(F) = p` (prime) and `ℓ` is a nonzero linear
form in `m = ℓ.vars.card` variables, then
`𝒮(ℓ ^ d) = ∏_{e ∈ Nat.digits p d} choose (e + m - 1) (m - 1)`. -/
theorem sparsity_linearForm_pow_charP {p : ℕ} [CharP F p] (hp : p.Prime)
    {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ) (hne : ℓ ≠ 0) (d : ℕ) :
    sparsity (ℓ ^ d) =
      ((Nat.digits p d).map fun e ↦ Nat.choose (e + ℓ.vars.card - 1) (ℓ.vars.card - 1)).prod := by
  classical
  obtain ⟨hsum, hcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  have hS : ℓ.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    exact hne hsum
  suffices hgen : ∀ (n : ℕ) (c : σ → F), (∀ i ∈ ℓ.vars, c i ≠ 0) →
      sparsity ((∑ i ∈ ℓ.vars, C (c i) * X i) ^ n) =
        ((Nat.digits p n).map fun e ↦ Nat.choose (e + ℓ.vars.card - 1) (ℓ.vars.card - 1)).prod by
    conv_lhs => rw [hsum]
    exact hgen d _ hcoeffs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc
    by_cases hn : n = 0
    · subst hn
      simp only [pow_zero, Nat.digits_zero, List.map_nil, List.prod_nil]
      exact sparsity_monomial one_ne_zero
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
      have hr : n % p < p := Nat.mod_lt n hp.pos
      have hq : n / p < n := Nat.div_lt_self hpos hp.one_lt
      have hdig : Nat.digits p n = (n % p) :: Nat.digits p (n / p) :=
        Nat.digits_def' hp.one_lt hpos
      rw [hdig, List.map_cons, List.prod_cons]
      have hpow_eq : (∑ i ∈ ℓ.vars, C (c i) * X i) ^ n =
          (∑ i ∈ ℓ.vars, C (c i) * X i) ^ (n % p) *
            aeval (fun i ↦ X i ^ p) ((∑ i ∈ ℓ.vars, C (c i ^ p) * X i) ^ (n / p)) := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
        congr 1
        have hfrob : (∑ i ∈ ℓ.vars, C (c i) * X i) ^ p =
            aeval (fun i ↦ X i ^ p) (∑ i ∈ ℓ.vars, C (c i ^ p) * X i) := by
          have : Fact p.Prime := ⟨hp⟩
          rw [sum_pow_char, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_mul, map_pow, algHom_C, algebraMap_eq, aeval_X, mul_pow]
        rw [hfrob, ← map_pow]
      rw [hpow_eq]
      have hlt_exp : ∀ m ∈ ((∑ i ∈ ℓ.vars, C (c i) * X i) ^ (n % p)).support, ∀ i, m i < p := by
        intro m hm i
        have hhom : ((∑ i ∈ ℓ.vars, C (c i) * X i) ^ (n % p)).IsHomogeneous (n % p) := by
          have h1 : (∑ i ∈ ℓ.vars, C (c i) * X i).IsHomogeneous 1 :=
            IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul (isHomogeneous_X F j) (c j)
          simpa [mul_one] using h1.pow (n % p)
        have hdeg : m.sum (fun _ e ↦ e) = n % p := by
          have h1 := hhom (mem_support_iff.mp hm)
          rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
          exact h1
        have hle : m i ≤ m.sum (fun _ e ↦ e) := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        omega
      rw [sparsity_mul_expand_charP p hp.pos hlt_exp]
      congr 1
      · rw [sparsity_sum_C_mul_X_pow_of_multinomial_ne_zero ℓ.vars c hc (n % p)]
        · exact card_piAntidiag_eq_choose hS (n % p)
        · intro k hk
          have hsum_k : ∑ i ∈ ℓ.vars, k i = n % p := (Finset.mem_piAntidiag.mp hk).1
          have hdvd : Nat.multinomial ℓ.vars k ∣ Nat.factorial (n % p) := by
            refine ⟨∏ i ∈ ℓ.vars, Nat.factorial (k i), ?_⟩
            rw [mul_comm, Nat.multinomial_spec, hsum_k]
          intro h0
          have hpdvd : p ∣ Nat.multinomial ℓ.vars k := (CharP.cast_eq_zero_iff F p _).mp h0
          exact ((Nat.Prime.dvd_factorial hp).not.mpr (by omega)) (hpdvd.trans hdvd)
      · exact ih (n / p) hq (fun i ↦ c i ^ p) (fun i hi ↦ pow_ne_zero p (hc i hi))

/-- Base-`p` digits of `p ^ k - 1` are `k` copies of `p - 1`. -/
theorem digits_pow_sub_one {p : ℕ} (hp : 1 < p) (k : ℕ) :
    Nat.digits p (p ^ k - 1) = List.replicate k (p - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < p ^ (k + 1) - 1 := by
      have : 1 < p ^ (k + 1) := one_lt_pow₀ hp (Nat.succ_ne_zero k)
      omega
    rw [Nat.digits_def' hp hpos, List.replicate_succ]
    have h1 : p ^ (k + 1) - 1 = (p - 1) + p * (p ^ k - 1) := by
      have hge : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      zify [hge, Nat.one_le_pow (k + 1) p (by omega), Nat.le_of_lt hp]
      ring
    have hmod : (p ^ (k + 1) - 1) % p = p - 1 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (p ^ (k + 1) - 1) / p = p ^ k - 1 := by
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod, hdiv, ih]

/-- Observation 23 (Part 1): If `ℓ` is a linear form in exactly two variables and
`FullSparsityDeg F d` holds, then `𝒮(ℓ ^ d) = d + 1`. -/
theorem sparsity_linearForm_pow_two_vars {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    (hcard : ℓ.vars.card = 2) {d : ℕ} (hd : FullSparsityDeg F d) :
    sparsity (ℓ ^ d) = d + 1 := by
  have hne : ℓ ≠ 0 := by
    intro h0; rw [h0, vars_zero_eq_empty, Finset.card_empty] at hcard; omega
  rcases hd with h0 | hlt | ⟨k, rfl⟩
  · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
    rw [sparsity_linearForm_pow_charZero hℓ hne d, hcard]
    simp [Nat.choose_one_right]
  · have hp_ne : ringChar F ≠ 0 := by omega
    have hp : (ringChar F).Prime :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
    rw [sparsity_linearForm_pow_charP hp hℓ hne d, hcard]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [Nat.digits_of_lt (ringChar F) d hd0 hlt]
      simp [Nat.choose_one_right]
  · by_cases h0 : ringChar F = 0
    · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
      rw [sparsity_linearForm_pow_charZero hℓ hne _, hcard]
      simp [Nat.choose_one_right]
    · have hp : (ringChar F).Prime :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
      rw [sparsity_linearForm_pow_charP hp hℓ hne _, hcard, digits_pow_sub_one hp.one_lt k]
      simp only [List.map_replicate, List.prod_replicate]
      have hch : Nat.choose (ringChar F - 1 + 2 - 1) (2 - 1) = ringChar F := by
        rw [show ringChar F - 1 + 2 - 1 = ringChar F by omega,
          show (2 : ℕ) - 1 = 1 by rfl, Nat.choose_one_right]
      rw [hch]
      have hpos : 1 ≤ ringChar F ^ k := Nat.one_le_pow k _ hp.pos
      omega

/-- Observation 23 (Part 2): If `ℓ` is a linear form in at least two variables and
`FullSparsityDeg F d` holds, then `𝒮(ℓ ^ d) ≥ d + 1`. -/
theorem sparsity_linearForm_pow_ge_two_vars {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    (hcard : 2 ≤ ℓ.vars.card) {d : ℕ} (hd : FullSparsityDeg F d) :
    d + 1 ≤ sparsity (ℓ ^ d) := by
  have hne : ℓ ≠ 0 := by
    intro h0; rw [h0, vars_zero_eq_empty, Finset.card_empty] at hcard; omega
  have hchoose_ge : ∀ e m : ℕ, 2 ≤ m → e + 1 ≤ Nat.choose (e + m - 1) (m - 1) := by
    intro e m hm
    have hsymm : Nat.choose (e + m - 1) (m - 1) = Nat.choose (e + m - 1) e := by
      rw [show e + m - 1 = e + (m - 1) by omega, Nat.choose_symm_add]
    rw [hsymm]
    calc e + 1 = Nat.choose (e + 1) e := by
          rw [Nat.choose_symm_add, Nat.choose_one_right]
      _ ≤ Nat.choose (e + m - 1) e := Nat.choose_le_choose e (by omega)
  rcases hd with h0 | hlt | ⟨k, rfl⟩
  · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
    rw [sparsity_linearForm_pow_charZero hℓ hne d]
    exact hchoose_ge d ℓ.vars.card hcard
  · have hp_ne : ringChar F ≠ 0 := by omega
    have hp : (ringChar F).Prime :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
    rw [sparsity_linearForm_pow_charP hp hℓ hne d]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [Nat.digits_of_lt (ringChar F) d hd0 hlt]
      simpa using hchoose_ge d ℓ.vars.card hcard
  · by_cases h0 : ringChar F = 0
    · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
      rw [sparsity_linearForm_pow_charZero hℓ hne _]
      exact hchoose_ge _ ℓ.vars.card hcard
    · have hp : (ringChar F).Prime :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
      rw [sparsity_linearForm_pow_charP hp hℓ hne _, digits_pow_sub_one hp.one_lt k]
      simp only [List.map_replicate, List.prod_replicate]
      have h1 : ringChar F ≤ Nat.choose (ringChar F - 1 + ℓ.vars.card - 1) (ℓ.vars.card - 1) := by
        simpa [Nat.sub_add_cancel hp.pos] using hchoose_ge (ringChar F - 1) ℓ.vars.card hcard
      have hpos : 1 ≤ ringChar F ^ k := Nat.one_le_pow k _ hp.pos
      calc ringChar F ^ k - 1 + 1 = ringChar F ^ k := Nat.sub_add_cancel hpos
        _ ≤ _ := Nat.pow_le_pow_left h1 k

/-- For a linear form in at least three variables over characteristic `0`,
`𝒮(ℓ ^ d) ≥ (d ^ 2 + 3 * d + 2) / 2`. -/
theorem sparsity_linearForm_pow_ge_three_vars_charZero [CharZero F] {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ) (hcard : 3 ≤ ℓ.vars.card) (d : ℕ) :
    (d ^ 2 + 3 * d + 2) / 2 ≤ sparsity (ℓ ^ d) := by
  have hne : ℓ ≠ 0 := by
    intro h0; rw [h0, vars_zero_eq_empty, Finset.card_empty] at hcard; omega
  rw [sparsity_linearForm_pow_charZero hℓ hne d]
  have hsymm : Nat.choose (d + ℓ.vars.card - 1) (ℓ.vars.card - 1) =
      Nat.choose (d + ℓ.vars.card - 1) d := by
    rw [show d + ℓ.vars.card - 1 = d + (ℓ.vars.card - 1) by omega, Nat.choose_symm_add]
  rw [hsymm]
  have h2 : Nat.choose (d + 2) d = (d ^ 2 + 3 * d + 2) / 2 := by
    have hsym : Nat.choose (d + 2) d = Nat.choose (d + 2) 2 := by
      rw [Nat.choose_symm_add]
    rw [hsym, Nat.choose_two_right]
    congr 1
    have : d + 2 - 1 = d + 1 := by omega
    rw [this]; ring
  rw [← h2]
  exact Nat.choose_le_choose d (by omega)

/-- Over any field `F` with `FullSparsityDeg F d`, if `ℓ` is a linear form in at least three
variables, then `(d + 1) ^ 3 ≤ (𝒮(ℓ ^ d)) ^ 2`. In particular, when `d + 1 ≥ B ^ 2`, we have
`B ^ 3 ≤ 𝒮(ℓ ^ d)`. -/
theorem pow_three_le_sq_sparsity_linearForm_pow_three_vars {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ) (hcard : 3 ≤ ℓ.vars.card) {d : ℕ} (hd : FullSparsityDeg F d) :
    (d + 1) ^ 3 ≤ (sparsity (ℓ ^ d)) ^ 2 := by
  have hne : ℓ ≠ 0 := by
    intro h0; rw [h0, vars_zero_eq_empty, Finset.card_empty] at hcard; omega
  have hchoose3 : ∀ e m : ℕ, 3 ≤ m →
      (e + 1) * (e + 2) / 2 ≤ Nat.choose (e + m - 1) (m - 1) := by
    intro e m hm
    have hsymm : Nat.choose (e + m - 1) (m - 1) = Nat.choose (e + m - 1) e := by
      rw [show e + m - 1 = e + (m - 1) by omega, Nat.choose_symm_add]
    rw [hsymm]
    have h2 : Nat.choose (e + 2) e = (e + 1) * (e + 2) / 2 := by
      have hsym : Nat.choose (e + 2) e = Nat.choose (e + 2) 2 := by
        rw [Nat.choose_symm_add]
      rw [hsym, Nat.choose_two_right]
      have : e + 2 - 1 = e + 1 := by omega
      rw [this, mul_comm]
    rw [← h2]
    exact Nat.choose_le_choose e (by omega)
  have hsq_ineq : ∀ e : ℕ, (e + 1) ^ 3 ≤ ((e + 1) * (e + 2) / 2) ^ 2 := by
    intro e
    have heven : 2 ∣ (e + 1) * (e + 2) := (Nat.even_mul_succ_self (e + 1)).two_dvd
    have hmul : 2 * ((e + 1) * (e + 2) / 2) = (e + 1) * (e + 2) := Nat.mul_div_cancel' heven
    have h4 : 4 * ((e + 1) * (e + 2) / 2) ^ 2 = ((e + 1) * (e + 2)) ^ 2 := by
      calc 4 * ((e + 1) * (e + 2) / 2) ^ 2 = (2 * ((e + 1) * (e + 2) / 2)) ^ 2 := by ring
        _ = ((e + 1) * (e + 2)) ^ 2 := by rw [hmul]
    have hpoly : 4 * (e + 1) ^ 3 ≤ ((e + 1) * (e + 2)) ^ 2 := by nlinarith [sq_nonneg e]
    omega
  rcases hd with h0 | hlt | ⟨k, rfl⟩
  · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
    rw [sparsity_linearForm_pow_charZero hℓ hne d]
    exact (hsq_ineq d).trans (Nat.pow_le_pow_left (hchoose3 d ℓ.vars.card hcard) 2)
  · have hp_ne : ringChar F ≠ 0 := by omega
    have hp : (ringChar F).Prime :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
    rw [sparsity_linearForm_pow_charP hp hℓ hne d]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [Nat.digits_of_lt (ringChar F) d hd0 hlt]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact (hsq_ineq d).trans (Nat.pow_le_pow_left (hchoose3 d ℓ.vars.card hcard) 2)
  · by_cases h0 : ringChar F = 0
    · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
      rw [sparsity_linearForm_pow_charZero hℓ hne _]
      exact (hsq_ineq _).trans (Nat.pow_le_pow_left (hchoose3 _ ℓ.vars.card hcard) 2)
    · have hp : (ringChar F).Prime :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
      rw [sparsity_linearForm_pow_charP hp hℓ hne _, digits_pow_sub_one hp.one_lt k]
      simp only [List.map_replicate, List.prod_replicate]
      have hbase : (ringChar F) ^ 3 ≤
          (Nat.choose (ringChar F - 1 + ℓ.vars.card - 1) (ℓ.vars.card - 1)) ^ 2 := by
        have h1 := hsq_ineq (ringChar F - 1)
        have h2 := hchoose3 (ringChar F - 1) ℓ.vars.card hcard
        have h3 := h1.trans (Nat.pow_le_pow_left h2 2)
        simpa [Nat.sub_add_cancel hp.pos] using h3
      have hpos : 1 ≤ ringChar F ^ k := Nat.one_le_pow k _ hp.pos
      calc (ringChar F ^ k - 1 + 1) ^ 3 = (ringChar F ^ k) ^ 3 := by rw [Nat.sub_add_cancel hpos]
        _ = (ringChar F ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((Nat.choose (ringChar F - 1 + ℓ.vars.card - 1) (ℓ.vars.card - 1)) ^ 2) ^ k :=
            Nat.pow_le_pow_left hbase k
        _ = (Nat.choose (ringChar F - 1 + ℓ.vars.card - 1) (ℓ.vars.card - 1) ^ k) ^ 2 := by
            rw [← pow_mul, ← pow_mul, mul_comm]

/-- For a linear form `ℓ` and constant `c₀`, the sparsity of `(ℓ + C c₀) ^ d` equals the
sparsity of the homogenized linear form `(rename Sum.inl ℓ + C c₀ * X (Sum.inr ())) ^ d`. -/
theorem sparsity_affineForm_pow_eq_homogenized {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    (c₀ : F) (d : ℕ) :
    sparsity ((ℓ + C c₀) ^ d) =
      sparsity ((rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())) ^ d) := by
  classical
  have hL : (ℓ + C c₀) ^ d =
      ∑ r ∈ Finset.range (d + 1), C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, ← C_pow, C_eq_natCast]
    ring
  have hR : (rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())) ^ d =
      ∑ r ∈ Finset.range (d + 1),
        X (Sum.inr ()) ^ (d - r) *
          rename Sum.inl (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← C_pow, map_mul, rename_C, map_mul, map_pow, map_pow, C_eq_natCast]
    ring
  rw [hL, hR]
  have hdisjL : ((Finset.range (d + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun r ↦
      (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r).support := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
    have hh1 := isHomogeneous_C_mul (by simpa [mul_one] using hℓ.pow r₁)
      (((Nat.choose d r₁ : ℕ) : F) * c₀ ^ (d - r₁))
    have hh2 := isHomogeneous_C_mul (by simpa [mul_one] using hℓ.pow r₂)
      (((Nat.choose d r₂ : ℕ) : F) * c₀ ^ (d - r₂))
    exact (hh1 (mem_support_iff.mp hm₁)).symm.trans (hh2 (mem_support_iff.mp hm₂))
  have hdisjR : ((Finset.range (d + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun r ↦
      (X (Sum.inr ()) ^ (d - r) *
        rename (Sum.inl : σ → σ ⊕ Unit)
          (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r)).support := by
    intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
    have hdeg_inr : ∀ (r : ℕ) (p : MvPolynomial σ F),
        m ∈ (X (Sum.inr ()) ^ (d - r) * rename (Sum.inl : σ → σ ⊕ Unit) p).support →
          m (Sum.inr ()) = d - r := by
      intro r p hm
      rw [X_pow_eq_monomial] at hm
      have hsub := support_mul _ _ hm
      rw [Finset.mem_add] at hsub
      rcases hsub with ⟨a, ha, b, hb, rfl⟩
      have ha' := Finset.mem_singleton.mp (support_monomial_subset ha)
      subst ha'
      have hb0 : b (Sum.inr ()) = 0 := by
        by_contra hbn
        have hmem := (mem_vars_iff_mem_support (Sum.inr ())).mpr
          ⟨b, hb, Finsupp.mem_support_iff.mpr hbn⟩
        rcases mem_vars_rename Sum.inl p hmem with ⟨_, _, hcontra⟩
        exact Sum.inl_ne_inr hcontra
      simp [hb0]
    have e1 := hdeg_inr r₁ _ hm₁
    have e2 := hdeg_inr r₂ _ hm₂
    omega
  rw [sparsity_sum_of_pairwise_disjoint_support _ _ hdisjL,
    sparsity_sum_of_pairwise_disjoint_support _ _ hdisjR]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sparsity_X_pow_mul]
  have hsup : (rename (Sum.inl : σ → σ ⊕ Unit)
      (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r)).support =
      (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r).support.image
        (Finsupp.mapDomain Sum.inl) := by
    ext m
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hm
      rw [rename_eq_aeval, aeval_def, eval₂_eq] at hm
      have hsum := support_sum (mem_support_iff.mpr hm)
      rw [Finset.mem_biUnion] at hsum
      rcases hsum with ⟨k, hk, hmk⟩
      have heq : m = k.mapDomain Sum.inl := by
        have hmon : (C ((C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r).coeff k) *
            ∏ i ∈ k.support, (X (Sum.inl i) : MvPolynomial (σ ⊕ Unit) F) ^ k i) =
            monomial (k.mapDomain Sum.inl)
              ((C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r).coeff k) := by
          rw [monomial_eq]
          congr 1
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod]
        simp only [Function.comp_apply, algebraMap_eq] at hmk
        rw [hmon] at hmk
        exact Finset.mem_singleton.mp (support_monomial_subset hmk)
      exact ⟨k, mem_support_iff.mp hk, heq.symm⟩
    · rintro ⟨k, hk, rfl⟩
      rwa [coeff_rename_mapDomain Sum.inl Sum.inl_injective]
  simp_rw [sparsity_spec]
  rw [hsup, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective Sum.inl_injective)]

/-- Observation 24 (Part 1): For `d ≥ 1`, a linear form `ℓ`, and `c₀ ≠ 0`,
`𝒮((ℓ + c₀) ^ d) ≥ 𝒮(ℓ ^ d) + 1`. -/
theorem sparsity_affineForm_pow_ge_succ {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    (c₀ : F) (hc₀ : c₀ ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    sparsity (ℓ ^ d) + 1 ≤ sparsity ((ℓ + C c₀) ^ d) := by
  classical
  have htop : homogeneousComponent d ((ℓ + C c₀) ^ d) = ℓ ^ d := by
    have hshift : (ℓ + C c₀) ^ d =
        ℓ ^ d + ∑ r ∈ Finset.range d, C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, ← C_pow, C_eq_natCast]; ring
    rw [hshift, map_add,
      homogeneousComponent_of_isHomogeneous_same (by simpa [mul_one] using hℓ.pow d), map_sum]
    have hzero : ∀ r ∈ Finset.range d,
        homogeneousComponent d
          (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r) = 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hh := isHomogeneous_C_mul (by simpa [mul_one] using hℓ.pow r)
        (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r))
      exact homogeneousComponent_of_isHomogeneous_ne hh (by omega)
    rw [Finset.sum_eq_zero hzero, add_zero]
  have hconst : ((ℓ + C c₀) ^ d).coeff 0 = c₀ ^ d := by
    rw [← constantCoeff_eq, map_pow, map_add, constantCoeff_C]
    have hℓ0 : constantCoeff ℓ = 0 := by
      rw [constantCoeff_eq]
      by_contra hne
      have hdeg := hℓ hne
      simp at hdeg
    rw [hℓ0, zero_add]
  have h0_mem : (0 : σ →₀ ℕ) ∈ ((ℓ + C c₀) ^ d).support :=
    mem_support_iff.mpr (by rw [hconst]; exact pow_ne_zero d hc₀)
  have hsub : (ℓ ^ d).support ⊆ ((ℓ + C c₀) ^ d).support := by
    intro m hm
    rw [← htop, mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with hdeg
    · exact mem_support_iff.mpr hm
    · exact absurd rfl hm
  have h0_not : (0 : σ →₀ ℕ) ∉ (ℓ ^ d).support := by
    intro h0
    have hhomd : (ℓ ^ d).IsHomogeneous d := by simpa [mul_one] using hℓ.pow d
    have hdeg := hhomd (mem_support_iff.mp h0)
    simp at hdeg
    omega
  have hinsert : insert (0 : σ →₀ ℕ) (ℓ ^ d).support ⊆ ((ℓ + C c₀) ^ d).support :=
    Finset.insert_subset h0_mem hsub
  calc sparsity (ℓ ^ d) + 1 = (insert (0 : σ →₀ ℕ) (ℓ ^ d).support).card :=
        (Finset.card_insert_of_notMem h0_not).symm
    _ ≤ sparsity ((ℓ + C c₀) ^ d) := Finset.card_le_card hinsert

/-- Helper: `rename Sum.inl ℓ + C c₀ * X (Sum.inr ())` is a linear form whose `vars` contains
`insert (Sum.inr ()) (ℓ.vars.image Sum.inl)` when `c₀ ≠ 0`. -/
private theorem isLinearForm_homogenized [DecidableEq σ] {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ)
    {c₀ : F} (hc₀ : c₀ ≠ 0) :
    IsLinearForm (rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())) ∧
      insert (Sum.inr ()) (ℓ.vars.image (Sum.inl : σ → σ ⊕ Unit)) ⊆
        (rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())).vars := by
  classical
  let ℓ' : MvPolynomial (σ ⊕ Unit) F := rename Sum.inl ℓ + C c₀ * X (Sum.inr ())
  have hℓ' : IsLinearForm ℓ' := by
    refine IsHomogeneous.add ?_ (isHomogeneous_C_mul (isHomogeneous_X F (Sum.inr ())) c₀)
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mpr hℓ
  obtain ⟨_, hcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  refine ⟨hℓ', fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl | ⟨v, hv, rfl⟩
  · rw [mem_vars_iff_mem_support]
    refine ⟨Finsupp.single (Sum.inr ()) 1, mem_support_iff.mpr ?_, by simp⟩
    rw [show ((rename Sum.inl ℓ + C c₀ * X (Sum.inr ()) : MvPolynomial (σ ⊕ Unit) F).coeff
      (Finsupp.single (Sum.inr ()) 1)) = (rename Sum.inl ℓ).coeff (Finsupp.single (Sum.inr ()) 1) +
      (C c₀ * X (Sum.inr ())).coeff (Finsupp.single (Sum.inr ()) 1) from rfl,
      coeff_C_mul, coeff_X]
    simp only [↓reduceIte, mul_one]
    have h0 : (rename (Sum.inl : σ → σ ⊕ Unit) ℓ).coeff (Finsupp.single (Sum.inr ()) 1) = 0 := by
      by_contra hne0
      have hmem := (mem_vars_iff_mem_support (Sum.inr ())).mpr
        ⟨Finsupp.single (Sum.inr ()) 1, mem_support_iff.mpr hne0, by simp⟩
      rcases mem_vars_rename Sum.inl ℓ hmem with ⟨_, _, hcontra⟩
      exact Sum.inl_ne_inr hcontra
    rw [h0, zero_add]
    exact hc₀
  · rw [mem_vars_iff_mem_support]
    refine ⟨Finsupp.single (Sum.inl v) 1, mem_support_iff.mpr ?_, by simp⟩
    rw [show ((rename Sum.inl ℓ + C c₀ * X (Sum.inr ()) : MvPolynomial (σ ⊕ Unit) F).coeff
      (Finsupp.single (Sum.inl v) 1)) = (rename Sum.inl ℓ).coeff (Finsupp.single (Sum.inl v) 1) +
      (C c₀ * X (Sum.inr ())).coeff (Finsupp.single (Sum.inl v) 1) from rfl,
      coeff_C_mul, coeff_X]
    have hne_s : Finsupp.single (Sum.inr ()) 1 ≠ Finsupp.single (Sum.inl v) 1 := by
      intro h
      have := congrArg (fun f : σ ⊕ Unit →₀ ℕ ↦ f (Sum.inr ())) h
      simp at this
    simp only [hne_s, ↓reduceIte, mul_zero, add_zero]
    have hmap : Finsupp.single (Sum.inl v : σ ⊕ Unit) 1 =
        (Finsupp.single v 1).mapDomain (Sum.inl : σ → σ ⊕ Unit) := by
      simp [Finsupp.mapDomain_single]
    rw [hmap, coeff_rename_mapDomain Sum.inl Sum.inl_injective]
    exact hcoeffs v hv

/-- Observation 24 (Part 2): For a nonzero linear form `ℓ`, `c₀ ≠ 0`, and `FullSparsityDeg F d`,
`𝒮((ℓ + c₀) ^ d) ≥ d + 1`. -/
theorem sparsity_affineForm_pow_ge_d_add_one {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    (hne : ℓ ≠ 0) {c₀ : F} (hc₀ : c₀ ≠ 0) {d : ℕ} (hd : FullSparsityDeg F d) :
    d + 1 ≤ sparsity ((ℓ + C c₀) ^ d) := by
  classical
  rw [sparsity_affineForm_pow_eq_homogenized hℓ c₀ d]
  obtain ⟨hℓ', hsub⟩ := isLinearForm_homogenized hℓ hc₀
  obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars hℓ
  have h1 : 1 ≤ ℓ.vars.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    exact hne hsum
  have hnotmem : Sum.inr () ∉ ℓ.vars.image (Sum.inl : σ → σ ⊕ Unit) := by simp
  have hcard : 2 ≤ (rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())).vars.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ Sum.inl_injective]
      at this
    omega
  exact sparsity_linearForm_pow_ge_two_vars hℓ' hcard hd

/-- For a linear form `ℓ` in at least two variables, `c₀ ≠ 0`, and `FullSparsityDeg F d`,
`(d + 1) ^ 3 ≤ (𝒮((ℓ + C c₀) ^ d)) ^ 2`. -/
theorem pow_three_le_sq_sparsity_affineForm_pow_two_vars {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ) (hcard : 2 ≤ ℓ.vars.card) {c₀ : F} (hc₀ : c₀ ≠ 0) {d : ℕ}
    (hd : FullSparsityDeg F d) :
    (d + 1) ^ 3 ≤ (sparsity ((ℓ + C c₀) ^ d)) ^ 2 := by
  classical
  rw [sparsity_affineForm_pow_eq_homogenized hℓ c₀ d]
  obtain ⟨hℓ', hsub⟩ := isLinearForm_homogenized hℓ hc₀
  have hnotmem : Sum.inr () ∉ ℓ.vars.image (Sum.inl : σ → σ ⊕ Unit) := by simp
  have hcard' : 3 ≤ (rename (Sum.inl : σ → σ ⊕ Unit) ℓ + C c₀ * X (Sum.inr ())).vars.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ Sum.inl_injective]
      at this
    omega
  exact pow_three_le_sq_sparsity_linearForm_pow_three_vars hℓ' hcard' hd

end Observations22To24


end Papers.lipics_icalp_2024_16
