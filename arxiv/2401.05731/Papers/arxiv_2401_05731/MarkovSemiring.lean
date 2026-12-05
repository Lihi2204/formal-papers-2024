module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Congruence.Hom
public import Papers.arxiv_2401_05731.IdempotentBasis

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Congruence.Basic

/-!
# Markov Semirings, Gröbner-Shirshov Bases, and Normal Forms

This module formalizes Section 4 of Xiaohui Niu, Wenxi Li, and Zhongzhi Wang,
*On Gröbner-Shirshov bases for Markov semirings* (`arXiv:2401.05731`):

## Main definitions

- `IsMarkovChain`: the Markov chain relation in any idempotent complement semiring
  (Definition 4.1).
- `MarkovRelSc`, `markovCon`, `MarkovSemiring`: the congruence `≡_{ρₙ}` on `S_c[X]` and the
  Markov semiring `Mₙ[X] := S_c[X] / ≡_{ρₙ}` (Definition 4.1).
- `markovBadSet`, `markovGoodSet`: the forbidden atom index set
  `Kₙ = ⋃_{i=1}^{n-2} ((A₁ ∪ ⋯ ∪ Aᵢ) ∩ A_{i+1}^c ∩ A_{i+2})` and its complement `D \ Kₙ`.
- `MarkovXYRel`, `markovXYCon`: the presentation of `Mₙ[X]` in `Rig[X̃ ∪ Y]` obtained by adjoining
  the Markov relations to `R₁^comp`.
- `MarkovGBRel`, `markovGBCon`, `markovGBPolys`: the Gröbner-Shirshov basis relations `(r₁)`–`(r₈)`
  of Theorems 4.1 and 4.2.
- `literalK5`, `LiteralMarkov5GBRel`, `literalMarkov5GBPolys`: the literal printed set `K₅` from
  Theorem 4.1 (`paper.md`, lines 512, 521, 540), containing `24` in place of `27`.
- `markovBadSetRev`, `MarkovRelScRev`, `markovConRev`: reversed Markov chain objects for
  Remark 4.2.

## Main results

- `valuation_cond_entropy`, `valuation_cond_mutual_info`: algebraic conditional-entropy and
  conditional-mutual-information identities for additive-inclusion valuations on `S_c[X]`
  (Section 4, lines 442–458).
- `mem_markovBadSet_iff_exists_gap`: combinatorial gap characterization of `Kₙ`.
- `markovSemiringEquivXY`, `markovXYCon_eq_markovGBCon`, `markovSemiringEquivBoolSet`:
  structural isomorphism `Mₙ[X] ≃+* BoolSetSemiring {k // k ∉ Kₙ}`.
- `theorem4_2_ideal_eq`, `theorem4_2_isGroebnerShirshovBasis`, `theorem4_2_algebraEquiv`:
  Theorem 4.2 (Gröbner-Shirshov basis for `k Mₙ[X]`).
- `corollary4_2_normalForm`, `corollary4_2_normalForm_bijective`: Corollary 4.2 (normal forms
  with strict inclusion `B ⊊ D \ Kₙ`), together with `markovFullSum_not_mem_irr`,
  `markovFullSum_eq_one_in_markovSemiring`, and `markovNonStrict_not_injective` showing that
  non-strict `B ⊆ D \ Kₙ` (`paper.md`, line 570) includes a reducible element equal to `1`.
- `markovBadSet_five_eq`, `theorem4_1_markov5_isGroebnerShirshovBasis`: Theorem 4.1 for `n = 5`
  with the true set `K₅`, together with `literalK5_ideal_ne_markov5_ideal` showing that the
  printed `K₅` containing `24` instead of `27` generates a different ideal in `k Rig[X̃ ∪ Y]`.
- `markovGoodSet_five_eq`, `corollary4_1_normalForm`: Corollary 4.1 matching `paper.md`, line 551.
- `markovGoodSet_three_eq`, `markovGoodSet_four_eq`, `remark4_1_normalForm_three`,
  `remark4_1_normalForm_four`: Remark 4.1 for `n = 3, 4`.
- `remark4_2_markovBadSet_eq_rev`, `remark4_2_markovCon_eq_rev`,
  `remark4_2_isMarkovChain_iff_rev`: Remark 4.2 (reversibility of Markov chains).
- `section4_nonvacuity_witness`: concrete joint non-vacuity witness at `n = 5` over `ℚ`.
-/

public section

namespace Papers.arxiv_2401_05731

universe u v

variable {k : Type v}

/-! ### Information-measure valuation identities on `S_c[X]` (Section 4, lines 442–458) -/

/-- For any `AddCommGroup`-valued function `f` on `S_c[X]` satisfying `f(θ) = 0` and
`f(x · y) = f(x) + f(y) - f(x ∘ y)`, the conditional-entropy identity
`f(xᵢ · xⱼᶜ) = f(xᵢ ∘ xⱼ) - f(xⱼ)` holds (Section 4, line 450). -/
theorem valuation_cond_entropy {M : Type u} [AddCommGroup M] {n : ℕ} (hn : 0 < n)
    (f : ScSemiring n → M) (hf0 : f 0 = 0)
    (hfmul : ∀ x y : ScSemiring n, f (x * y) = f x + f y - f (x + y)) (i j : Fin n) :
    f (scEta n i * scCompl n j) = f (scEta n i + scEta n j) - f (scEta n j) := by
  let e := scSemiringEquivBoolSet hn
  have hmul0 : (scEta n i * scCompl n j) * scEta n j = 0 := by
    apply e.injective
    ext x
    simp only [e, map_mul, map_zero, BoolSetSemiring.toSet_mul, BoolSetSemiring.toSet_zero,
      scSemiringEquivBoolSet_scEta, scSemiringEquivBoolSet_scCompl, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hfalse⟩, htrue⟩
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  have hadd_eq : scEta n i * scCompl n j + scEta n j = scEta n i + scEta n j := by
    apply e.injective
    ext x
    simp only [e, map_add, map_mul, BoolSetSemiring.toSet_add, BoolSetSemiring.toSet_mul,
      scSemiringEquivBoolSet_scEta, scSemiringEquivBoolSet_scCompl, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases x.val.testBit j.val <;> simp
  have h := hfmul (scEta n i * scCompl n j) (scEta n j)
  rw [hmul0, hf0, hadd_eq] at h
  exact eq_sub_of_add_eq (sub_eq_zero.1 h.symm)

/-- For any `AddCommGroup`-valued function `f` on `S_c[X]` satisfying `f(x · y) = f(x) + f(y) -
f(x ∘ y)`, the conditional-mutual-information identity
`f(xᵢ · xⱼᶜ · xₖ) = f(xᵢ · xⱼᶜ) + f(xₖ · xⱼᶜ) - f((xᵢ ∘ xₖ) · xⱼᶜ)` holds
(Section 4, line 455). -/
theorem valuation_cond_mutual_info {M : Type u} [AddCommGroup M] {n : ℕ} (hn : 0 < n)
    (f : ScSemiring n → M)
    (hfmul : ∀ x y : ScSemiring n, f (x * y) = f x + f y - f (x + y)) (i j l : Fin n) :
    f (scEta n i * scCompl n j * scEta n l) =
      f (scEta n i * scCompl n j) + f (scEta n l * scCompl n j) -
        f ((scEta n i + scEta n l) * scCompl n j) := by
  let e := scSemiringEquivBoolSet hn
  have hprod : (scEta n i * scCompl n j) * (scEta n l * scCompl n j) =
      scEta n i * scCompl n j * scEta n l := by
    apply e.injective
    ext x
    simp only [e, map_mul, BoolSetSemiring.toSet_mul, scSemiringEquivBoolSet_scEta,
      scSemiringEquivBoolSet_scCompl, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hsum : scEta n i * scCompl n j + scEta n l * scCompl n j =
      (scEta n i + scEta n l) * scCompl n j :=
    (add_mul _ _ _).symm
  rw [← hprod, hfmul, hsum]

/-! ### Definition 4.1: Markov chain and Markov semiring `Mₙ[X]` -/

/-- **Definition 4.1 (Markov chain predicate)**: elements `x₁, …, xₙ` in an idempotent complement
semiring `S` form a Markov chain `x₁ → x₂ → ⋯ → xₙ` if
`(x₁ ∘ ⋯ ∘ xᵢ) · x_{i+1}ᶜ · x_{i+2} = θ` for all `1 ≤ i ≤ n - 2`. -/
def IsMarkovChain {n : ℕ} {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (x : Fin n → S) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < n),
    (∑ j : Fin (i + 1), x ⟨j.val, by omega⟩) *
      semiringCompl (x ⟨i + 1, by omega⟩) * x ⟨i + 2, hi⟩ = 0

/-- The `i`-th Markov relation element `(x₁ ∘ ⋯ ∘ x_{i+1}) · x_{i+2}ᶜ · x_{i+3}` in `S_c[X]`
(0-based index `i` with `i + 2 < n`). -/
noncomputable def markovGenSc (n : ℕ) (i : ℕ) (hi : i + 2 < n) : ScSemiring n :=
  (∑ j : Fin (i + 1), scEta n ⟨j.val, by omega⟩) *
    scCompl n ⟨i + 1, by omega⟩ * scEta n ⟨i + 2, hi⟩

/-- Generating relation for `≡_{ρₙ}` on `S_c[X]` (Definition 4.1). -/
inductive MarkovRelSc (n : ℕ) : ScSemiring n → ScSemiring n → Prop
  | step (i : ℕ) (hi : i + 2 < n) : MarkovRelSc n (markovGenSc n i hi) 0

/-- The congruence `≡_{ρₙ}` on `S_c[X]` (Definition 4.1). -/
noncomputable def markovCon (n : ℕ) : RingCon (ScSemiring n) :=
  ringConGen (MarkovRelSc n)

theorem markovCon_of {n : ℕ} {u v : ScSemiring n} (h : MarkovRelSc n u v) :
    markovCon n u v :=
  RingConGen.Rel.of u v h

theorem markovCon_le {n : ℕ} {c : RingCon (ScSemiring n)} :
    markovCon n ≤ c ↔ ∀ u v, MarkovRelSc n u v → c u v :=
  RingCon.ringConGen_le

/-- **Definition 4.1**: The Markov semiring `Mₙ[X] := S_c[X] / ≡_{ρₙ}`. -/
public abbrev MarkovSemiring (n : ℕ) := (markovCon n).Quotient

/-- Canonical image of generator `xᵢ` in the Markov semiring `Mₙ[X]`. -/
noncomputable def markovEta (n : ℕ) (i : Fin n) : MarkovSemiring n :=
  (markovCon n).mk' (scEta n i)

/-! ### Forbidden index set `Kₙ`, gap characterization, and reversed set `Kₙ^rev` -/

/-- The forbidden atom index set
`Kₙ = ⋃_{i=1}^{n-2} ((A₁ ∪ ⋯ ∪ Aᵢ) ∩ A_{i+1}^c ∩ A_{i+2})` (Theorem 4.2, line 560). -/
def markovBadSet (n : ℕ) : Finset (Fin (2 ^ n)) :=
  (Finset.range (n - 2)).biUnion fun i ↦
    if hi : i + 2 < n then
      ((Finset.range (i + 1)).biUnion fun j ↦
        if hj : j < n then bitSetA n ⟨j, hj⟩ else ∅) ∩
        bitSetAc n ⟨i + 1, by omega⟩ ∩ bitSetA n ⟨i + 2, hi⟩
    else ∅

/-- The surviving atom index set `D \ Kₙ = {0, …, 2ⁿ - 1} \ Kₙ`. -/
def markovGoodSet (n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ \ markovBadSet n

theorem mem_markovBadSet_iff {n : ℕ} {k : Fin (2 ^ n)} :
    k ∈ markovBadSet n ↔
      ∃ i : ℕ, i + 2 < n ∧
        (∃ j : Fin (i + 1), k.val.testBit j.val = true) ∧
          k.val.testBit (i + 1) = false ∧ k.val.testBit (i + 2) = true := by
  unfold markovBadSet
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi_rng, hk⟩
    have hi : i + 2 < n := by omega
    simp only [hi, ↓reduceDIte, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range] at hk
    rcases hk with ⟨⟨⟨j, hj_rng, hAj⟩, hAc⟩, hA⟩
    have hj : j < n := by omega
    simp only [hj, ↓reduceDIte, mem_bitSetA_iff] at hAj
    rw [mem_bitSetAc_iff] at hAc
    rw [mem_bitSetA_iff] at hA
    exact ⟨i, hi, ⟨⟨j, hj_rng⟩, hAj⟩, hAc, hA⟩
  · rintro ⟨i, hi, ⟨j, hj_bit⟩, hAc, hA⟩
    refine ⟨i, by omega, ?_⟩
    simp only [hi, ↓reduceDIte, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨⟨⟨j.val, j.isLt, ?_⟩, ?_⟩, ?_⟩
    · have hj : j.val < n := by omega
      simp only [hj, ↓reduceDIte, mem_bitSetA_iff]
      exact hj_bit
    · rw [mem_bitSetAc_iff]; exact hAc
    · rw [mem_bitSetA_iff]; exact hA

theorem mem_markovBadSet_iff_exists_gap {n : ℕ} {k : Fin (2 ^ n)} :
    k ∈ markovBadSet n ↔
      ∃ a b c : Fin n, a < b ∧ b < c ∧
        k.val.testBit a.val = true ∧ k.val.testBit b.val = false ∧ k.val.testBit c.val = true := by
  rw [mem_markovBadSet_iff]
  constructor
  · rintro ⟨i, hi, ⟨j, hj⟩, hAc, hA⟩
    exact ⟨⟨j.val, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, hi⟩,
      Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega), hj, hAc, hA⟩
  · rintro ⟨a, b, c, hab, hbc, ha, hb, hc⟩
    classical
    have hex : ∃ r : ℕ, b.val < r ∧ r < n ∧ k.val.testBit r = true :=
      ⟨c.val, Fin.mk_lt_mk.1 hbc, c.isLt, hc⟩
    let c₀ := Nat.find hex
    obtain ⟨hbc₀, hc₀_lt, hc₀_bit⟩ := Nat.find_spec hex
    have hmin : ∀ r, r < c₀ → ¬(b.val < r ∧ r < n ∧ k.val.testBit r = true) :=
      fun r hr ↦ Nat.find_min hex hr
    have ha_lt_b : a.val < b.val := Fin.mk_lt_mk.1 hab
    have hc₀_ge2 : 2 ≤ c₀ := by omega
    refine ⟨c₀ - 2, by omega, ⟨⟨a.val, by omega⟩, ha⟩, ?_, ?_⟩
    · have hidx : c₀ - 2 + 1 = c₀ - 1 := by omega
      rw [hidx]
      by_cases hprev : c₀ - 1 = b.val
      · rw [hprev]; exact hb
      · have hlt : c₀ - 1 < c₀ := by omega
        have hnot := hmin (c₀ - 1) hlt
        cases htb : k.val.testBit (c₀ - 1) with
        | false => rfl
        | true => exfalso; exact hnot ⟨by omega, by omega, htb⟩
    · have hidx : c₀ - 2 + 2 = c₀ := by omega
      rw [hidx]; exact hc₀_bit

theorem zero_notMem_markovBadSet (n : ℕ) :
    (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ∉ markovBadSet n := by
  rw [mem_markovBadSet_iff]
  rintro ⟨_, _, ⟨_, h⟩, _, _⟩
  simp at h

theorem markovGoodSet_nonempty (n : ℕ) : (markovGoodSet n).Nonempty := by
  refine ⟨⟨0, Nat.two_pow_pos n⟩, ?_⟩
  rw [markovGoodSet, Finset.mem_sdiff]
  exact ⟨Finset.mem_univ _, zero_notMem_markovBadSet n⟩

/-- The reversed forbidden atom index set
`Kₙ^rev = ⋃_{i=1}^{n-2} ((Aₙ ∪ ⋯ ∪ A_{n-i+1}) ∩ A_{n-i}^c ∩ A_{n-i-1})` (Remark 4.2, line 573). -/
def markovBadSetRev (n : ℕ) : Finset (Fin (2 ^ n)) :=
  (Finset.range (n - 2)).biUnion fun i ↦
    if hi : i + 2 < n then
      ((Finset.range (i + 1)).biUnion fun j ↦
        if hj : j < n then bitSetA n (⟨j, hj⟩ : Fin n).rev else ∅) ∩
        bitSetAc n (⟨i + 1, by omega⟩ : Fin n).rev ∩ bitSetA n (⟨i + 2, hi⟩ : Fin n).rev
    else ∅

theorem mem_markovBadSetRev_iff {n : ℕ} {k : Fin (2 ^ n)} :
    k ∈ markovBadSetRev n ↔
      ∃ i : ℕ, i + 2 < n ∧
        (∃ j : Fin (i + 1), k.val.testBit (n - 1 - j.val) = true) ∧
          k.val.testBit (n - 2 - i) = false ∧ k.val.testBit (n - 3 - i) = true := by
  unfold markovBadSetRev
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi_rng, hk⟩
    have hi : i + 2 < n := by omega
    simp only [hi, ↓reduceDIte, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range] at hk
    rcases hk with ⟨⟨⟨j, hj_rng, hAj⟩, hAc⟩, hA⟩
    have hj : j < n := by omega
    simp only [hj, ↓reduceDIte, mem_bitSetA_iff, Fin.val_rev] at hAj
    rw [mem_bitSetAc_iff, Fin.val_rev] at hAc
    rw [mem_bitSetA_iff, Fin.val_rev] at hA
    have h1 : n - (i + 1 + 1) = n - 2 - i := by omega
    have h2 : n - (i + 2 + 1) = n - 3 - i := by omega
    have h3 : n - (j + 1) = n - 1 - j := by omega
    rw [h3] at hAj; rw [h1] at hAc; rw [h2] at hA
    exact ⟨i, hi, ⟨⟨j, hj_rng⟩, hAj⟩, hAc, hA⟩
  · rintro ⟨i, hi, ⟨j, hj_bit⟩, hAc, hA⟩
    refine ⟨i, by omega, ?_⟩
    simp only [hi, ↓reduceDIte, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨⟨⟨j.val, j.isLt, ?_⟩, ?_⟩, ?_⟩
    · have hj : j.val < n := by omega
      simp only [hj, ↓reduceDIte, mem_bitSetA_iff, Fin.val_rev]
      have h3 : n - (j.val + 1) = n - 1 - j.val := by omega
      rw [h3]; exact hj_bit
    · rw [mem_bitSetAc_iff, Fin.val_rev]
      have h1 : n - (i + 1 + 1) = n - 2 - i := by omega
      rw [h1]; exact hAc
    · rw [mem_bitSetA_iff, Fin.val_rev]
      have h2 : n - (i + 2 + 1) = n - 3 - i := by omega
      rw [h2]; exact hA

/-- **Remark 4.2 (part 1)**: `Kₙ = ⋃_{i=1}^{n-2} ((Aₙ ∪ ⋯ ∪ A_{n-i+1}) ∩ A_{n-i}^c ∩ A_{n-i-1})`. -/
theorem remark4_2_markovBadSet_eq_rev (n : ℕ) : markovBadSet n = markovBadSetRev n := by
  ext k
  rw [mem_markovBadSet_iff_exists_gap, mem_markovBadSetRev_iff]
  constructor
  · rintro ⟨a, b, c, hab, hbc, ha, hb, hc⟩
    classical
    have hex : ∃ t : ℕ, n - 1 - b.val < t ∧ t < n ∧ k.val.testBit (n - 1 - t) = true := by
      refine ⟨n - 1 - a.val, by omega, by omega, ?_⟩
      have hsub : n - 1 - (n - 1 - a.val) = a.val := by omega
      rw [hsub]; exact ha
    let t₀ := Nat.find hex
    obtain ⟨hbt₀, ht₀_lt, ht₀_bit⟩ := Nat.find_spec hex
    have hmin : ∀ t, t < t₀ → ¬(n - 1 - b.val < t ∧ t < n ∧ k.val.testBit (n - 1 - t) = true) :=
      fun t ht ↦ Nat.find_min hex ht
    have hlt_bc : b.val < c.val := Fin.mk_lt_mk.1 hbc
    have ht₀_ge2 : 2 ≤ t₀ := by omega
    refine ⟨t₀ - 2, by omega, ⟨⟨n - 1 - c.val, by omega⟩, ?_⟩, ?_, ?_⟩
    · have hsub : n - 1 - (n - 1 - c.val) = c.val := by omega
      rw [hsub]; exact hc
    · have hidx : n - 2 - (t₀ - 2) = n - 1 - (t₀ - 1) := by omega
      rw [hidx]
      by_cases hprev : t₀ - 1 = n - 1 - b.val
      · rw [hprev]
        have hsub : n - 1 - (n - 1 - b.val) = b.val := by omega
        rw [hsub]; exact hb
      · have hnot := hmin (t₀ - 1) (by omega)
        cases htb : k.val.testBit (n - 1 - (t₀ - 1)) with
        | false => rfl
        | true => exfalso; exact hnot ⟨by omega, by omega, htb⟩
    · have hidx : n - 3 - (t₀ - 2) = n - 1 - t₀ := by omega
      rw [hidx]; exact ht₀_bit
  · rintro ⟨i, hi, ⟨j, hj⟩, hAc, hA⟩
    exact ⟨⟨n - 3 - i, by omega⟩, ⟨n - 2 - i, by omega⟩, ⟨n - 1 - j.val, by omega⟩,
      Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega), hA, hAc, hj⟩

/-! ### Presentations of `Mₙ[X]` in `Rig[X̃ ∪ Y]` and Theorem 4.2 -/

/-- The `i`-th Markov relation polynomial `(x₁ ∘ ⋯ ∘ x_{i+1}) · x_{i+2}ᶜ · x_{i+3}` in
`Rig[X̃ ∪ Y]`. -/
noncomputable def markovGenXY (n : ℕ) (i : ℕ) (hi : i + 2 < n) : MvPolynomial (GenXY n) ℕ :=
  (∑ j : Fin (i + 1), MvPolynomial.X (GenXY.pos ⟨j.val, by omega⟩)) *
    MvPolynomial.X (GenXY.comp ⟨i + 1, by omega⟩) * MvPolynomial.X (GenXY.pos ⟨i + 2, hi⟩)

/-- Defining relations for `Mₙ[X]` in `Rig[X̃ ∪ Y]` (Section 4, lines 468–477 generalized to `n`):
`R₁^comp` together with the Markov chain relations `(x₁ ∘ ⋯ ∘ xᵢ) · x_{i+1}ᶜ · x_{i+2} = θ`. -/
inductive MarkovXYRel (n : ℕ) : MvPolynomial (GenXY n) ℕ → MvPolynomial (GenXY n) ℕ → Prop
  | r1Comp {u v} (h : R1CompRel n u v) : MarkovXYRel n u v
  | markov (i : ℕ) (hi : i + 2 < n) : MarkovXYRel n (markovGenXY n i hi) 0

/-- Congruence generated by `MarkovXYRel n` on `Rig[X̃ ∪ Y]`. -/
noncomputable def markovXYCon (n : ℕ) : RingCon (MvPolynomial (GenXY n) ℕ) :=
  ringConGen (MarkovXYRel n)

/-- Relations `(r₁)`–`(r₈)` of Theorems 4.1 and 4.2 for `Mₙ[X]`. -/
inductive MarkovGBRel (n : ℕ) : MvPolynomial (GenXY n) ℕ → MvPolynomial (GenXY n) ℕ → Prop
  | r1_mul_self (k : Fin (2 ^ n)) :
      MarkovGBRel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k))
        (MvPolynomial.X (GenXY.atom k))
  | r2_mul_ne (k j : Fin (2 ^ n)) (h : k ≠ j) :
      MarkovGBRel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) 0
  | r3_pos (i : Fin n) :
      MarkovGBRel n (MvPolynomial.X (GenXY.pos i))
        (∑ j ∈ bitSetA n i, MvPolynomial.X (GenXY.atom j))
  | r4_comp (i : Fin n) :
      MarkovGBRel n (MvPolynomial.X (GenXY.comp i))
        (∑ j ∈ bitSetAc n i, MvPolynomial.X (GenXY.atom j))
  | r5_sum_good :
      MarkovGBRel n (∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j)) 1
  | r6_one_add_atom (k : Fin (2 ^ n)) :
      MarkovGBRel n (1 + MvPolynomial.X (GenXY.atom k)) 1
  | r7_one_add_one :
      MarkovGBRel n (1 + 1) 1
  | r8_bad (p : Fin (2 ^ n)) (hp : p ∈ markovBadSet n) :
      MarkovGBRel n (MvPolynomial.X (GenXY.atom p)) 0

/-- Congruence generated by `MarkovGBRel n` on `Rig[X̃ ∪ Y]`. -/
noncomputable def markovGBCon (n : ℕ) : RingCon (MvPolynomial (GenXY n) ℕ) :=
  ringConGen (MarkovGBRel n)

/-- Relation polynomials `Rₙ^GB` of Theorems 4.1 and 4.2 in `k Rig[X̃ ∪ Y]`. -/
def markovGBPolys (k : Type v) [Ring k] (n : ℕ) : Set (SemiringAlgebra k (GenXY n)) :=
  relPolys k (MarkovGBRel n)

theorem mem_markovGBPolys_iff [Ring k] {n : ℕ} {f : SemiringAlgebra k (GenXY n)} :
    f ∈ markovGBPolys k n ↔
      ∃ u v, MarkovGBRel n u v ∧ f = Finsupp.single u 1 - Finsupp.single v 1 :=
  mem_relPolys_iff

theorem markovGBPolys_eq (k : Type v) [Ring k] (n : ℕ) :
    markovGBPolys k n = relPolys k (MarkovGBRel n) := by
  rfl

theorem markovGBCon_eq_ringConGen (n : ℕ) : markovGBCon n = ringConGen (MarkovGBRel n) := by
  rfl

theorem markovGBRel_lt {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ} (h : MarkovGBRel n u v) :
    (paperMonomialOrder n).lt v u := by
  cases h with
  | r1_mul_self k => exact paperOrder_lt_mul_self n k
  | r2_mul_ne k j _ => exact paperOrder_zero_lt_mul n k j
  | r3_pos i => exact paperOrder_sum_atoms_lt_pos n i _
  | r4_comp i => exact paperOrder_sum_atoms_lt_comp n i _
  | r5_sum_good => exact paperOrder_one_lt_sum_atoms n (markovGoodSet n) (markovGoodSet_nonempty n)
  | r6_one_add_atom k => exact paperOrder_one_lt_one_add_atom n k
  | r7_one_add_one => exact paperOrder_one_lt_one_add_one n
  | r8_bad p _ => exact paperOrder_zero_lt_atom n p

theorem markovGBPolys_monic [Ring k] [Nontrivial k] (n : ℕ) :
    ∀ r ∈ markovGBPolys k n, (paperMonomialOrder n).IsMonic r := by
  intro r hr
  rcases mem_markovGBPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
  exact (paperMonomialOrder n).isMonic_sub_single (markovGBRel_lt huv)

private theorem sum_atoms_mul_of_orth {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (hy_self : ∀ k, y k * y k = y k) (hy_ne : ∀ k j, k ≠ j → y k * y j = 0)
    (S T : Finset ι) :
    (∑ k ∈ S, y k) * (∑ j ∈ T, y j) = ∑ k ∈ S ∩ T, y k := by
  rw [Finset.sum_mul]
  calc
    ∑ k ∈ S, y k * ∑ j ∈ T, y j
        = ∑ k ∈ S, if k ∈ T then y k else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceIte]
            rw [Finset.sum_eq_single k]
            · exact hy_self k
            · intro j _ hjk; exact hy_ne k j hjk.symm
            · intro hnot; exact (hnot hk).elim
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ hy_ne k j (fun h ↦ hk (h ▸ hj))
    _ = ∑ k ∈ S ∩ T, y k := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

private theorem sum_atoms_add_of_idem {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (hy_add : ∀ k, y k + y k = y k) (S T : Finset ι) :
    (∑ k ∈ S, y k) + (∑ j ∈ T, y j) = ∑ k ∈ S ∪ T, y k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, add_assoc, ih]
    by_cases haT : a ∈ T
    · have hmem : a ∈ S ∪ T := Finset.mem_union_right S haT
      rw [Finset.insert_union, Finset.insert_eq_of_mem hmem,
        ← Finset.add_sum_erase _ _ hmem, ← add_assoc, hy_add a]
    · have hnot : a ∉ S ∪ T := fun h ↦ (Finset.mem_union.1 h).elim ha haT
      rw [Finset.insert_union, Finset.sum_insert hnot]

private theorem sum_atoms_biUnion_of_idem {R : Type*} [CommSemiring R] {ι α : Type*}
    [DecidableEq ι] (y : ι → R) (hy_add : ∀ k, y k + y k = y k)
    (I : Finset α) (f : α → Finset ι) :
    ∑ a ∈ I, ∑ k ∈ f a, y k = ∑ k ∈ I.biUnion f, y k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, ih, sum_atoms_add_of_idem y hy_add, Finset.biUnion_insert]

private theorem map_markovGenXY_eq_sum {R : Type*} [CommSemiring R] {n : ℕ}
    (q : MvPolynomial (GenXY n) ℕ →+* R)
    (hy_self : ∀ k, q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom k)) =
      q (MvPolynomial.X (GenXY.atom k)))
    (hy_ne : ∀ k j, k ≠ j →
      q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom j)) = 0)
    (hy_add : ∀ k, q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k)) =
      q (MvPolynomial.X (GenXY.atom k)))
    (hx_pos : ∀ i, q (MvPolynomial.X (GenXY.pos i)) =
      ∑ j ∈ bitSetA n i, q (MvPolynomial.X (GenXY.atom j)))
    (hx_comp : ∀ i, q (MvPolynomial.X (GenXY.comp i)) =
      ∑ j ∈ bitSetAc n i, q (MvPolynomial.X (GenXY.atom j)))
    (i : ℕ) (hi : i + 2 < n) :
    q (markovGenXY n i hi) =
      ∑ k ∈ ((Finset.univ : Finset (Fin (i + 1))).biUnion fun j ↦
          bitSetA n ⟨j.val, by omega⟩) ∩ bitSetAc n ⟨i + 1, by omega⟩ ∩ bitSetA n ⟨i + 2, hi⟩,
        q (MvPolynomial.X (GenXY.atom k)) := by
  unfold markovGenXY
  rw [map_mul, map_mul, map_sum, hx_comp, hx_pos]
  have hsum_pos : (∑ j : Fin (i + 1), q (MvPolynomial.X (GenXY.pos ⟨j.val, by omega⟩))) =
      ∑ k ∈ (Finset.univ : Finset (Fin (i + 1))).biUnion (fun j ↦ bitSetA n ⟨j.val, by omega⟩),
        q (MvPolynomial.X (GenXY.atom k)) := by
    calc
      (∑ j : Fin (i + 1), q (MvPolynomial.X (GenXY.pos ⟨j.val, by omega⟩)))
          = ∑ j : Fin (i + 1), ∑ k ∈ bitSetA n ⟨j.val, by omega⟩,
              q (MvPolynomial.X (GenXY.atom k)) :=
        Finset.sum_congr rfl fun j _ ↦ hx_pos _
      _ = _ := sum_atoms_biUnion_of_idem (fun k ↦ q (MvPolynomial.X (GenXY.atom k))) hy_add _ _
  rw [hsum_pos, sum_atoms_mul_of_orth _ hy_self hy_ne, sum_atoms_mul_of_orth _ hy_self hy_ne]

/-- Equivalence of congruences `markovXYCon n = markovGBCon n` in `Rig[X̃ ∪ Y]`. -/
theorem markovXYCon_eq_markovGBCon (n : ℕ) : markovXYCon n = markovGBCon n := by
  apply le_antisymm
  · rw [markovXYCon, RingCon.ringConGen_le]
    intro u v huv
    let q := (markovGBCon n).mk'
    have hq_iff : ∀ a b, markovGBCon n a b ↔ q a = q b := fun a b ↦ by
      simp [q, RingCon.coe_mk', RingCon.eq]
    have hy_self : ∀ k, q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      rw [← map_mul, ← hq_iff]; exact RingConGen.Rel.of _ _ (MarkovGBRel.r1_mul_self k)
    have hy_ne : ∀ k j, k ≠ j →
        q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom j)) = 0 := fun k j h ↦ by
      rw [← map_mul, ← map_zero q, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovGBRel.r2_mul_ne k j h)
    have h11 : (1 : (markovGBCon n).Quotient) + 1 = 1 := by
      rw [← map_one q, ← map_add, ← hq_iff]; exact RingConGen.Rel.of _ _ MarkovGBRel.r7_one_add_one
    have hy_add : ∀ k, q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      calc
        q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k))
            = q (MvPolynomial.X (GenXY.atom k)) * (1 + 1) := by rw [mul_add, mul_one]
        _ = q (MvPolynomial.X (GenXY.atom k)) := by rw [h11, mul_one]
    have hx_pos : ∀ i, q (MvPolynomial.X (GenXY.pos i)) =
        ∑ j ∈ bitSetA n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]; exact RingConGen.Rel.of _ _ (MarkovGBRel.r3_pos i)
    have hx_comp : ∀ i, q (MvPolynomial.X (GenXY.comp i)) =
        ∑ j ∈ bitSetAc n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]; exact RingConGen.Rel.of _ _ (MarkovGBRel.r4_comp i)
    have hy_bad : ∀ p ∈ markovBadSet n, q (MvPolynomial.X (GenXY.atom p)) = 0 := fun p hp ↦ by
      rw [← map_zero q, ← hq_iff]; exact RingConGen.Rel.of _ _ (MarkovGBRel.r8_bad p hp)
    cases huv with
    | r1Comp h =>
      cases h with
      | r1_mul_self k => exact RingConGen.Rel.of _ _ (MarkovGBRel.r1_mul_self k)
      | r2_mul_ne k j hne => exact RingConGen.Rel.of _ _ (MarkovGBRel.r2_mul_ne k j hne)
      | r3_pos i => exact RingConGen.Rel.of _ _ (MarkovGBRel.r3_pos i)
      | r4_comp i => exact RingConGen.Rel.of _ _ (MarkovGBRel.r4_comp i)
      | r5_sum_all =>
        rw [hq_iff, map_sum, map_one]
        have hpart : (Finset.univ : Finset (Fin (2 ^ n))) = markovGoodSet n ∪ markovBadSet n := by
          ext k; simp [markovGoodSet]
        have hdisj : Disjoint (markovGoodSet n) (markovBadSet n) := by
          rw [markovGoodSet]; exact disjoint_sdiff_self_left
        rw [hpart, Finset.sum_union hdisj]
        have hbad0 : ∑ k ∈ markovBadSet n, q (MvPolynomial.X (GenXY.atom k)) = 0 :=
          Finset.sum_eq_zero hy_bad
        have hgood1 : ∑ k ∈ markovGoodSet n, q (MvPolynomial.X (GenXY.atom k)) = 1 := by
          rw [← map_sum, ← map_one q, ← hq_iff]
          exact RingConGen.Rel.of _ _ MarkovGBRel.r5_sum_good
        rw [hbad0, add_zero, hgood1]
      | r6_one_add_atom k => exact RingConGen.Rel.of _ _ (MarkovGBRel.r6_one_add_atom k)
      | r7_one_add_one => exact RingConGen.Rel.of _ _ MarkovGBRel.r7_one_add_one
    | markov i hi =>
      rw [hq_iff, map_zero, map_markovGenXY_eq_sum q hy_self hy_ne hy_add hx_pos hx_comp i hi]
      refine Finset.sum_eq_zero fun k hk ↦ hy_bad k ?_
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_biUnion] at hk
      rcases hk with ⟨⟨⟨j, _, hjA⟩, hAc⟩, hA⟩
      rw [mem_bitSetA_iff] at hjA hA
      rw [mem_bitSetAc_iff] at hAc
      exact mem_markovBadSet_iff.2 ⟨i, hi, ⟨j, hjA⟩, hAc, hA⟩
  · rw [markovGBCon, RingCon.ringConGen_le]
    intro u v huv
    let q := (markovXYCon n).mk'
    have hq_iff : ∀ a b, markovXYCon n a b ↔ q a = q b := fun a b ↦ by
      simp [q, RingCon.coe_mk', RingCon.eq]
    have hy_self : ∀ k, q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      rw [← map_mul, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r1_mul_self k))
    have hy_ne : ∀ k j, k ≠ j →
        q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom j)) = 0 := fun k j h ↦ by
      rw [← map_mul, ← map_zero q, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r2_mul_ne k j h))
    have h11 : (1 : (markovXYCon n).Quotient) + 1 = 1 := by
      rw [← map_one q, ← map_add, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp R1CompRel.r7_one_add_one)
    have hy_add : ∀ k, q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      calc
        q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k))
            = q (MvPolynomial.X (GenXY.atom k)) * (1 + 1) := by rw [mul_add, mul_one]
        _ = q (MvPolynomial.X (GenXY.atom k)) := by rw [h11, mul_one]
    have hx_pos : ∀ i, q (MvPolynomial.X (GenXY.pos i)) =
        ∑ j ∈ bitSetA n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r3_pos i))
    have hx_comp : ∀ i, q (MvPolynomial.X (GenXY.comp i)) =
        ∑ j ∈ bitSetAc n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r4_comp i))
    have hy_bad : ∀ p ∈ markovBadSet n, q (MvPolynomial.X (GenXY.atom p)) = 0 := by
      intro p hp
      obtain ⟨i, hi, ⟨j, hjA⟩, hAc, hA⟩ := mem_markovBadSet_iff.1 hp
      have hgen0 : q (markovGenXY n i hi) = 0 := by
        rw [← map_zero q, ← hq_iff]
        exact RingConGen.Rel.of _ _ (MarkovXYRel.markov i hi)
      rw [map_markovGenXY_eq_sum q hy_self hy_ne hy_add hx_pos hx_comp i hi] at hgen0
      let S := ((Finset.univ : Finset (Fin (i + 1))).biUnion fun r ↦
          bitSetA n ⟨r.val, by omega⟩) ∩ bitSetAc n ⟨i + 1, by omega⟩ ∩ bitSetA n ⟨i + 2, hi⟩
      have hpS : p ∈ S := by
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_biUnion]
        refine ⟨⟨⟨j, Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [mem_bitSetA_iff]; exact hjA
        · rw [mem_bitSetAc_iff]; exact hAc
        · rw [mem_bitSetA_iff]; exact hA
      have hmul : q (MvPolynomial.X (GenXY.atom p)) * ∑ k ∈ S, q (MvPolynomial.X (GenXY.atom k)) =
          q (MvPolynomial.X (GenXY.atom p)) := by
        rw [Finset.mul_sum, Finset.sum_eq_single p]
        · exact hy_self p
        · intro k _ hkp; exact hy_ne p k hkp.symm
        · intro hnot; exact (hnot hpS).elim
      calc
        q (MvPolynomial.X (GenXY.atom p))
            = q (MvPolynomial.X (GenXY.atom p)) *
                ∑ k ∈ S, q (MvPolynomial.X (GenXY.atom k)) := hmul.symm
        _ = q (MvPolynomial.X (GenXY.atom p)) * 0 := by rw [hgen0]
        _ = 0 := mul_zero _
    cases huv with
    | r1_mul_self k => exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r1_mul_self k))
    | r2_mul_ne k j h =>
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r2_mul_ne k j h))
    | r3_pos i => exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r3_pos i))
    | r4_comp i => exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r4_comp i))
    | r5_sum_good =>
      rw [hq_iff, map_sum, map_one]
      have hall : ∑ k : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom k)) = 1 := by
        rw [← map_sum, ← map_one q, ← hq_iff]
        exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp R1CompRel.r5_sum_all)
      have hpart : (Finset.univ : Finset (Fin (2 ^ n))) = markovGoodSet n ∪ markovBadSet n := by
        ext k; simp [markovGoodSet]
      have hdisj : Disjoint (markovGoodSet n) (markovBadSet n) := by
        rw [markovGoodSet]; exact disjoint_sdiff_self_left
      rw [hpart, Finset.sum_union hdisj, Finset.sum_eq_zero hy_bad, add_zero] at hall
      exact hall
    | r6_one_add_atom k =>
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp (R1CompRel.r6_one_add_atom k))
    | r7_one_add_one =>
      exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp R1CompRel.r7_one_add_one)
    | r8_bad p hp =>
      rw [hq_iff, map_zero]
      exact hy_bad p hp

private theorem ringConGen_r1CompRel_eq_rho2Con (n : ℕ) :
    ringConGen (R1CompRel n) = rho2Con n := by
  apply le_antisymm
  · rw [RingCon.ringConGen_le]
    intro u v huv
    cases huv with
    | r1_mul_self k => exact rho2Con_of (Rho2Rel.r1_mul_self k)
    | r2_mul_ne k j h => exact rho2Con_of (Rho2Rel.r2_mul_ne k j h)
    | r3_pos i => exact rho2Con_of (Rho2Rel.r4_pos i)
    | r4_comp i => exact rho2Con_of (Rho2Rel.r5_comp i)
    | r5_sum_all => exact rho2Con_of Rho2Rel.r6_sum_all
    | r6_one_add_atom k => exact rho2Con_of (Rho2Rel.r7_one_add_atom k)
    | r7_one_add_one => exact rho2Con_of Rho2Rel.r8_one_add_one
  · rw [rho2Con_le]
    intro u v huv
    cases huv with
    | r1_mul_self k => exact RingConGen.Rel.of _ _ (R1CompRel.r1_mul_self k)
    | r2_mul_ne k j h => exact RingConGen.Rel.of _ _ (R1CompRel.r2_mul_ne k j h)
    | r3_add_self k =>
      have h11 : ringConGen (R1CompRel n) (1 + 1) 1 :=
        RingConGen.Rel.of _ _ R1CompRel.r7_one_add_one
      have hmul := (ringConGen (R1CompRel n)).mul
        ((ringConGen (R1CompRel n)).refl (MvPolynomial.X (GenXY.atom k))) h11
      simpa [mul_add, mul_one] using hmul
    | r4_pos i => exact RingConGen.Rel.of _ _ (R1CompRel.r3_pos i)
    | r5_comp i => exact RingConGen.Rel.of _ _ (R1CompRel.r4_comp i)
    | r6_sum_all => exact RingConGen.Rel.of _ _ R1CompRel.r5_sum_all
    | r7_one_add_atom k => exact RingConGen.Rel.of _ _ (R1CompRel.r6_one_add_atom k)
    | r8_one_add_one => exact RingConGen.Rel.of _ _ R1CompRel.r7_one_add_one

/-- Canonical isomorphism `Mₙ[X] ≃+* Rig[X̃ ∪ Y] / ≡_{MarkovXY}` for `n ≥ 1`. -/
noncomputable def markovSemiringEquivXY {n : ℕ} (hn : 0 < n) :
    MarkovSemiring n ≃+* (markovXYCon n).Quotient := by
  let eSc : ScSemiring n ≃+* (ringConGen (R1CompRel n)).Quotient :=
    (scEquivRho1 n).trans (RingCon.congr (RingEquiv.refl _) (by
      ext x y
      have heq : rho1Con n = ringConGen (R1CompRel n) :=
        (proposition3_1_rho1Con_eq_rho2Con hn).trans (ringConGen_r1CompRel_eq_rho2Con n).symm
      exact Iff.of_eq (congrArg (fun c : RingCon _ ↦ c x y) heq)))
  have hle_xy : ringConGen (R1CompRel n) ≤ markovXYCon n := by
    rw [RingCon.ringConGen_le]
    intro u v huv
    exact RingConGen.Rel.of _ _ (MarkovXYRel.r1Comp huv)
  let qR1ToXY : (ringConGen (R1CompRel n)).Quotient →+* (markovXYCon n).Quotient :=
    (ringConGen (R1CompRel n)).lift (markovXYCon n).mk' (by
      intro u v huv
      rw [RingCon.ker_apply]
      simpa [RingCon.coe_mk'] using (markovXYCon n).eq.2 (hle_xy huv))
  let scToXY : ScSemiring n →+* (markovXYCon n).Quotient := qR1ToXY.comp eSc.toRingHom
  have hscToXY_mk' : ∀ p : MvPolynomial (GenX n) ℕ,
      scToXY ((rhoCon n).mk' p) = (markovXYCon n).mk' (inclXToXY n p) := by
    intro p
    change qR1ToXY (eSc ((rhoCon n).mk' p)) = _
    dsimp only [eSc, RingEquiv.trans_apply]
    rw [scEquivRho1_mk']
    rfl
  have hsc_le : markovCon n ≤ RingCon.ker scToXY := by
    rw [markovCon_le]
    intro u v huv
    cases huv with
    | step i hi =>
      rw [RingCon.ker_apply, map_zero]
      unfold markovGenSc
      rw [map_mul, map_mul, map_sum, scEta_apply, scCompl_apply, hscToXY_mk', hscToXY_mk',
        inclXToXY_pos_apply, inclXToXY_comp_apply]
      have hsum : (∑ j : Fin (i + 1), scToXY (scEta n ⟨j.val, by omega⟩)) =
          ∑ j : Fin (i + 1), (markovXYCon n).mk' (MvPolynomial.X (GenXY.pos ⟨j.val, by omega⟩)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [scEta_apply, hscToXY_mk', inclXToXY_pos_apply]
      rw [hsum, ← map_sum, ← map_mul, ← map_mul, ← map_zero (markovXYCon n).mk']
      change (markovXYCon n).mk' (markovGenXY n i hi) = (markovXYCon n).mk' 0
      simpa only [RingCon.coe_mk'] using
        (markovXYCon n).eq.2 (RingConGen.Rel.of _ _ (MarkovXYRel.markov i hi))
  let toFun : MarkovSemiring n →+* (markovXYCon n).Quotient := (markovCon n).lift scToXY hsc_le
  let xyRawToMarkov : MvPolynomial (GenXY n) ℕ →+* MarkovSemiring n :=
    ((markovCon n).mk'.comp eSc.symm.toRingHom).comp (ringConGen (R1CompRel n)).mk'
  have hxyRaw_pos : ∀ i : Fin n,
      xyRawToMarkov (MvPolynomial.X (GenXY.pos i)) = markovEta n i := by
    intro i
    change (markovCon n).mk'
        (eSc.symm ((ringConGen (R1CompRel n)).mk' (MvPolynomial.X (GenXY.pos i)))) =
      (markovCon n).mk' (scEta n i)
    congr 1
    apply eSc.injective
    rw [eSc.apply_symm_apply, scEta_apply]
    symm
    dsimp only [eSc, RingEquiv.trans_apply]
    rw [scEquivRho1_mk', inclXToXY_pos_apply]
    rfl
  have hxyRaw_comp : ∀ i : Fin n,
      xyRawToMarkov (MvPolynomial.X (GenXY.comp i)) = (markovCon n).mk' (scCompl n i) := by
    intro i
    change (markovCon n).mk'
        (eSc.symm ((ringConGen (R1CompRel n)).mk' (MvPolynomial.X (GenXY.comp i)))) =
      (markovCon n).mk' (scCompl n i)
    congr 1
    apply eSc.injective
    rw [eSc.apply_symm_apply, scCompl_apply]
    symm
    dsimp only [eSc, RingEquiv.trans_apply]
    rw [scEquivRho1_mk', inclXToXY_comp_apply]
    rfl
  have hxy_le : markovXYCon n ≤ RingCon.ker xyRawToMarkov := by
    rw [markovXYCon, RingCon.ringConGen_le]
    intro u v huv
    rw [RingCon.ker_apply]
    cases huv with
    | r1Comp h =>
      change (markovCon n).mk' (eSc.symm ((ringConGen (R1CompRel n)).mk' u)) =
        (markovCon n).mk' (eSc.symm ((ringConGen (R1CompRel n)).mk' v))
      have hmk : (ringConGen (R1CompRel n)).mk' u = (ringConGen (R1CompRel n)).mk' v := by
        simpa only [RingCon.coe_mk'] using
          (ringConGen (R1CompRel n)).eq.2 (RingConGen.Rel.of u v h)
      rw [hmk]
    | markov i hi =>
      rw [map_zero]
      unfold markovGenXY
      rw [map_mul, map_mul, map_sum, hxyRaw_comp, hxyRaw_pos]
      have hsum :
          (∑ j : Fin (i + 1), xyRawToMarkov (MvPolynomial.X (GenXY.pos ⟨j.val, by omega⟩))) =
          ∑ j : Fin (i + 1), markovEta n ⟨j.val, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ hxyRaw_pos _
      rw [hsum]
      change (∑ j : Fin (i + 1), (markovCon n).mk' (scEta n ⟨j.val, by omega⟩)) *
          (markovCon n).mk' (scCompl n ⟨i + 1, by omega⟩) *
          (markovCon n).mk' (scEta n ⟨i + 2, hi⟩) = 0
      rw [← map_sum, ← map_mul, ← map_mul, ← map_zero (markovCon n).mk']
      change (markovCon n).mk' (markovGenSc n i hi) = (markovCon n).mk' 0
      simpa only [RingCon.coe_mk'] using
        (markovCon n).eq.2 (markovCon_of (MarkovRelSc.step i hi))
  let invFun : (markovXYCon n).Quotient →+* MarkovSemiring n :=
    (markovXYCon n).lift xyRawToMarkov hxy_le
  have hleft : invFun.comp toFun = RingHom.id _ := by
    apply RingCon.Quotient.hom_ext
    apply RingCon.Quotient.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro m; simp [toFun, invFun, scToXY, xyRawToMarkov]
    · intro g
      simp only [RingHom.comp_apply, RingHom.id_apply, toFun, RingCon.lift_mk', hscToXY_mk', invFun]
      cases g with
      | pos i => rw [inclXToXY_pos_apply, hxyRaw_pos, markovEta, scEta_apply]
      | comp i => rw [inclXToXY_comp_apply, hxyRaw_comp, scCompl_apply]
  have hright : toFun.comp invFun = RingHom.id _ := by
    apply RingCon.Quotient.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro m; simp [toFun, invFun, scToXY, xyRawToMarkov]
    · intro g
      simp only [RingHom.comp_apply, RingHom.id_apply, invFun, RingCon.lift_mk']
      change scToXY (eSc.symm ((ringConGen (R1CompRel n)).mk' (MvPolynomial.X g))) =
        (markovXYCon n).mk' (MvPolynomial.X g)
      change qR1ToXY (eSc (eSc.symm ((ringConGen (R1CompRel n)).mk' (MvPolynomial.X g)))) = _
      rw [eSc.apply_symm_apply]
      rfl
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ RingHom.congr_fun hleft x
      right_inv := fun x ↦ RingHom.congr_fun hright x
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }

/-- Canonical isomorphism `Mₙ[X] ≃+* Rig[X̃ ∪ Y] / ≡_{MarkovGB}` for `n ≥ 1`. -/
noncomputable def markovSemiringEquivGB {n : ℕ} (hn : 0 < n) :
    MarkovSemiring n ≃+* (markovGBCon n).Quotient :=
  (markovSemiringEquivXY hn).trans (RingCon.congr (RingEquiv.refl _) (by
    ext x y
    exact Iff.of_eq (congrArg (fun c : RingCon _ ↦ c x y) (markovXYCon_eq_markovGBCon n))))

theorem evalBoolSetOn_respects_markovGBRel {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ}
    (h : MarkovGBRel n u v) :
    evalBoolSetOn { x : Fin (2 ^ n) | x ∉ markovBadSet n } u =
      evalBoolSetOn { x : Fin (2 ^ n) | x ∉ markovBadSet n } v := by
  let S : Set (Fin (2 ^ n)) := { x | x ∉ markovBadSet n }
  cases h with
  | r1_mul_self k => exact evalBoolSetOn_respects_rho2Rel S (Rho2Rel.r1_mul_self k)
  | r2_mul_ne k j hne => exact evalBoolSetOn_respects_rho2Rel S (Rho2Rel.r2_mul_ne k j hne)
  | r3_pos i => exact evalBoolSetOn_respects_rho2Rel S (Rho2Rel.r4_pos i)
  | r4_comp i => exact evalBoolSetOn_respects_rho2Rel S (Rho2Rel.r5_comp i)
  | r5_sum_good =>
    rw [evalBoolSetOn_sum_atoms, map_one]
    ext x
    simp only [BoolSetSemiring.toSet_one, Set.mem_ofPred_eq, Set.mem_univ, iff_true, markovGoodSet,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact x.2
  | r6_one_add_atom k => exact evalBoolSetOn_respects_rho2Rel S (Rho2Rel.r7_one_add_atom k)
  | r7_one_add_one => exact evalBoolSetOn_respects_rho2Rel S Rho2Rel.r8_one_add_one
  | r8_bad p hp =>
    rw [evalBoolSetOn_X_atom, map_zero]
    ext x
    simp only [BoolSetSemiring.toSet_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    exact x.2 (heq ▸ hp)

/-- **Corollary 4.2 (set characterization)**:
`Irr(Rₙ^GB) = {1} ∪ {∑_{k ∈ B} yₖ | B ⊊ D \ Kₙ}` (with strict inclusion `B ⊊ D \ Kₙ`). -/
theorem corollary4_2_normalForm [Field k] (n : ℕ) :
    Irr (paperMonomialOrder n) (markovGBPolys k n) = normalFormSet n (markovGoodSet n) := by
  have hgood : (Finset.univ \ markovBadSet n).Nonempty := markovGoodSet_nonempty n
  ext w
  rw [markovGoodSet, ← mem_irr_iff_mem_normalFormSet (markovBadSet n) hgood w, mem_irr_iff]
  constructor
  · intro hw
    have hrule : ∀ {u v}, MarkovGBRel n u v → ∀ a z, w ≠ MvPolynomial.monomial a 1 * u + z := by
      intro u v huv a z
      have hmem : Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ markovGBPolys k n :=
        mem_markovGBPolys_iff.2 ⟨u, v, huv, rfl⟩
      have hlm := (paperMonomialOrder n).leadingMonomial_sub_single (k := k) (markovGBRel_lt huv)
      simpa [hlm] using hw _ hmem a z
    refine ⟨fun k ↦ hrule (MarkovGBRel.r1_mul_self k),
      fun k j hkj ↦ hrule (MarkovGBRel.r2_mul_ne k j hkj),
      fun i ↦ hrule (MarkovGBRel.r3_pos i),
      fun i ↦ hrule (MarkovGBRel.r4_comp i),
      by simpa [markovGoodSet] using hrule MarkovGBRel.r5_sum_good,
      fun k ↦ hrule (MarkovGBRel.r6_one_add_atom k),
      hrule MarkovGBRel.r7_one_add_one,
      fun p hp ↦ hrule (MarkovGBRel.r8_bad p hp)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ r hr a z
    rcases mem_markovGBPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
    rw [(paperMonomialOrder n).leadingMonomial_sub_single (markovGBRel_lt huv)]
    cases huv with
    | r1_mul_self k => exact h1 k a z
    | r2_mul_ne k j hkj => exact h2 k j hkj a z
    | r3_pos i => exact h3 i a z
    | r4_comp i => exact h4 i a z
    | r5_sum_good => simpa [markovGoodSet] using h5 a z
    | r6_one_add_atom k => exact h6 k a z
    | r7_one_add_one => exact h7 a z
    | r8_bad p hp => exact h8 p hp a z

/-- **Theorem 4.2 (part 1)**: The Markov presentation `MarkovXYRel n` and the Gröbner-Shirshov
relation set `MarkovGBRel n` generate the exact same ideal in `k Rig[X̃ ∪ Y]`. -/
theorem theorem4_2_ideal_eq [CommRing k] (n : ℕ) :
    semiringIdeal (relPolys k (MarkovXYRel n)) = semiringIdeal (markovGBPolys k n) := by
  rw [markovGBPolys_eq]
  exact semiringIdeal_relPolys_eq_of_ringConGen_eq (markovXYCon_eq_markovGBCon n)

/-- **Theorem 4.2 (part 2)**: Under the monomial ordering `paperMonomialOrder n`, the relations
`(r₁)`–`(r₈)` form a Gröbner-Shirshov basis for `k Mₙ[X]`. -/
theorem theorem4_2_isGroebnerShirshovBasis [Field k] (n : ℕ) :
    IsGroebnerShirshovBasis (paperMonomialOrder n) (markovGBPolys k n) := by
  refine isGroebnerShirshovBasis_of_linearIndependent_irr (paperMonomialOrder n)
    (markovGBPolys_monic n) ?_
  refine linearIndependent_irr_of_evalBoolSetOn (markovBadSet n) ?_
    (by simpa [markovGoodSet] using corollary4_2_normalForm (k := k) n)
  intro r hr
  rcases mem_markovGBPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
  rw [map_sub]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [evalBoolSetOn_respects_markovGBRel huv, sub_self]

/-- **Theorem 4.2 (part 3)**: Canonical `k`-linear isomorphism
`k Rig[X̃ ∪ Y | Rₙ^GB] ≃ₗ[k] k Mₙ[X]` for `n ≥ 1`. -/
noncomputable def theorem4_2_algebraEquiv [CommRing k] {n : ℕ} (hn : 0 < n) :
    SemiringAlgebraQuot k (GenXY n) (markovGBPolys k n) ≃ₗ[k] (MarkovSemiring n →₀ k) :=
  (semiringAlgebraQuotEquivCongr (k := k) (MarkovGBRel n)).trans
    (Finsupp.domLCongr (markovSemiringEquivGB hn).symm.toEquiv)

/-- **Corollary 4.2 (bijection)**: For `n ≥ 1`, the normal forms
`{1} ∪ {∑_{k ∈ B} yₖ | B ⊊ D \ Kₙ}` map bijectively onto `Mₙ[X]`. -/
theorem corollary4_2_normalForm_bijective [Field k] {n : ℕ} (hn : 0 < n) :
    Function.Bijective
      (fun w : Irr (paperMonomialOrder n) (markovGBPolys k n) ↦
        (markovSemiringEquivGB hn).symm ((markovGBCon n).mk' w.1)) := by
  have hGS' : IsGroebnerShirshovBasis (paperMonomialOrder n) (relPolys k (MarkovGBRel n)) := by
    simpa [markovGBPolys_eq] using theorem4_2_isGroebnerShirshovBasis (k := k) n
  have h1 : Function.Bijective (fun w : Irr (paperMonomialOrder n) (markovGBPolys k n) ↦
      (markovGBCon n).mk' w.1) := by
    rw [markovGBPolys_eq, markovGBCon_eq_ringConGen]
    exact irr_bijective_to_quotient (k := k) (paperMonomialOrder n) hGS'
  exact (markovSemiringEquivGB hn).symm.bijective.comp h1

/-! ### Formalization Note 3: Non-strict `B ⊆ D \ Kₙ` in Corollary 4.2 (`paper.md`, line 570) -/

/-- The full sum `∑_{j ∈ D \ Kₙ} yⱼ` is the leading term of `(r₅)`, hence NOT irreducible in
`Irr(Rₙ^GB)` (Formalization Note 3). -/
theorem markovFullSum_not_mem_irr [Field k] (n : ℕ) :
    (∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j)) ∉
      Irr (paperMonomialOrder n) (markovGBPolys k n) := by
  rw [mem_irr_iff]
  push Not
  refine ⟨Finsupp.single (∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j)) 1 -
      Finsupp.single 1 1,
    mem_markovGBPolys_iff.2 ⟨_, _, MarkovGBRel.r5_sum_good, rfl⟩, 0, 0, ?_⟩
  rw [(paperMonomialOrder n).leadingMonomial_sub_single (markovGBRel_lt MarkovGBRel.r5_sum_good)]
  simp

/-- In `Mₙ[X]`, the full sum `∑_{j ∈ D \ Kₙ} yⱼ` equals `1` (Formalization Note 3). -/
theorem markovFullSum_eq_one_in_markovSemiring {n : ℕ} (hn : 0 < n) :
    (markovSemiringEquivGB hn).symm
      ((markovGBCon n).mk' (∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j))) = 1 := by
  have hmk : (markovGBCon n).mk' (∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j)) = 1 := by
    rw [← map_one (markovGBCon n).mk']
    simpa only [RingCon.coe_mk'] using
      (markovGBCon n).eq.2 (RingConGen.Rel.of _ _ MarkovGBRel.r5_sum_good)
  rw [hmk, map_one]

/-- Counterexample for literal non-strict `B ⊆ D \ Kₙ` (`paper.md`, line 570): the non-strict
candidate set fails injectivity into `Mₙ[X]` because `1` and `∑_{j ∈ D \ Kₙ} yⱼ` are distinct
elements of `Rig[X̃ ∪ Y]` with the same image `1 ∈ Mₙ[X]`. -/
theorem markovNonStrict_not_injective {n : ℕ} (hn : 0 < n) :
    ¬Set.InjOn
      (fun w : MvPolynomial (GenXY n) ℕ ↦
        (markovSemiringEquivGB hn).symm ((markovGBCon n).mk' w))
      ({1} ∪ { w | ∃ B : Finset (Fin (2 ^ n)), B ⊆ markovGoodSet n ∧
        w = ∑ j ∈ B, MvPolynomial.X (GenXY.atom j) }) := by
  intro hinj
  let w₁ : MvPolynomial (GenXY n) ℕ := 1
  let w₂ : MvPolynomial (GenXY n) ℕ := ∑ j ∈ markovGoodSet n, MvPolynomial.X (GenXY.atom j)
  have hw₁ : w₁ ∈ ({1} ∪ { w | ∃ B : Finset (Fin (2 ^ n)), B ⊆ markovGoodSet n ∧
      w = ∑ j ∈ B, MvPolynomial.X (GenXY.atom j) }) := Or.inl rfl
  have hw₂ : w₂ ∈ ({1} ∪ { w | ∃ B : Finset (Fin (2 ^ n)), B ⊆ markovGoodSet n ∧
      w = ∑ j ∈ B, MvPolynomial.X (GenXY.atom j) }) :=
    Or.inr ⟨markovGoodSet n, Finset.Subset.refl _, rfl⟩
  have heq : (markovSemiringEquivGB hn).symm ((markovGBCon n).mk' w₁) =
      (markovSemiringEquivGB hn).symm ((markovGBCon n).mk' w₂) := by
    rw [map_one, map_one]
    exact (markovFullSum_eq_one_in_markovSemiring hn).symm
  have h12 : w₁ = w₂ := hinj hw₁ hw₂ heq
  have hlt : (paperMonomialOrder n).lt w₁ w₂ :=
    paperOrder_one_lt_sum_atoms n (markovGoodSet n) (markovGoodSet_nonempty n)
  rw [← h12] at hlt
  exact (paperMonomialOrder n).irrefl w₁ hlt

/-! ### Theorem 4.1, Corollary 4.1, Remark 4.1, and Formalization Note 2 (`n = 5`, `24` vs `27`) -/

/-- Exact value of `K₅`: the 16 elements of `⋃_{i=1}^3 ((A₁ ∪ ⋯ ∪ Aᵢ) ∩ A_{i+1}^c ∩ A_{i+2})`,
containing `27` (`11011₂`) and NOT `24` (`11000₂`). -/
theorem markovBadSet_five_eq :
    markovBadSet 5 = {5, 13, 21, 29, 9, 10, 11, 25, 26, 27, 17, 18, 19, 20, 22, 23} := by
  ext k
  rw [mem_markovBadSet_iff_exists_gap]
  revert k
  decide

/-- **Theorem 4.1**: For `n = 5`, the relations `(r₁)`–`(r₈)` with the true set
`K₅ = {5, 13, 21, 29, 9, 10, 11, 25, 26, 27, 17, 18, 19, 20, 22, 23}` form a Gröbner-Shirshov
basis for `k M₅[X]`. -/
theorem theorem4_1_markov5_isGroebnerShirshovBasis [Field k] :
    IsGroebnerShirshovBasis (paperMonomialOrder 5) (markovGBPolys k 5) :=
  theorem4_2_isGroebnerShirshovBasis (k := k) 5

/-- Exact value of `D \ K₅` matching Corollary 4.1 (`paper.md`, line 551) verbatim. -/
theorem markovGoodSet_five_eq :
    markovGoodSet 5 = {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 24, 28, 30, 31} := by
  ext k
  simp only [markovGoodSet, Finset.mem_sdiff, Finset.mem_univ, true_and, markovBadSet_five_eq]
  revert k
  decide

/-- **Corollary 4.1**: The normal form of `M₅[X]` is
`{1} ∪ {∑_{k ∈ B} yₖ | B ⊊ {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 24, 28, 30, 31}}`. -/
theorem corollary4_1_normalForm [Field k] :
    Irr (paperMonomialOrder 5) (markovGBPolys k 5) =
      normalFormSet 5 {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 24, 28, 30, 31} := by
  rw [← markovGoodSet_five_eq]
  exact corollary4_2_normalForm (k := k) 5

/-- Exact surviving index set `D \ K₃ = {0, 1, 2, 3, 4, 6, 7}` (Remark 4.1). -/
theorem markovGoodSet_three_eq : markovGoodSet 3 = {0, 1, 2, 3, 4, 6, 7} := by
  ext k
  simp only [markovGoodSet, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_markovBadSet_iff_exists_gap]
  revert k
  decide

/-- Exact surviving index set `D \ K₄ = {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15}` (Remark 4.1). -/
theorem markovGoodSet_four_eq : markovGoodSet 4 = {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15} := by
  ext k
  simp only [markovGoodSet, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_markovBadSet_iff_exists_gap]
  revert k
  decide

/-- **Remark 4.1 (`n = 3`)**: Normal form of `M₃[X]`. -/
theorem remark4_1_normalForm_three [Field k] :
    Irr (paperMonomialOrder 3) (markovGBPolys k 3) =
      normalFormSet 3 {0, 1, 2, 3, 4, 6, 7} := by
  rw [← markovGoodSet_three_eq]
  exact corollary4_2_normalForm (k := k) 3

/-- **Remark 4.1 (`n = 4`)**: Normal form of `M₄[X]`. -/
theorem remark4_1_normalForm_four [Field k] :
    Irr (paperMonomialOrder 4) (markovGBPolys k 4) =
      normalFormSet 4 {0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15} := by
  rw [← markovGoodSet_four_eq]
  exact corollary4_2_normalForm (k := k) 4

/-- The literal printed set `K₅^lit` from Theorem 4.1 (`paper.md`, lines 512, 521, 540), which
lists `24` in place of `27`. -/
def literalK5 : Finset (Fin 32) :=
  {5, 13, 21, 29, 9, 10, 11, 24, 25, 26, 17, 18, 19, 20, 22, 23}

/-- Formalization Note 2 witness: `24` is in `literalK5` but NOT in the true `K₅`, while `27` is
in the true `K₅` but NOT in `literalK5`. -/
theorem literalK5_discrepancy :
    ((24 : Fin 32) ∈ literalK5 ∧ (24 : Fin 32) ∉ markovBadSet 5) ∧
      ((27 : Fin 32) ∈ markovBadSet 5 ∧ (27 : Fin 32) ∉ literalK5) := by
  rw [markovBadSet_five_eq]
  decide

/-- Literal relation set of Theorem 4.1 (`paper.md`, lines 534–543) using `literalK5`. -/
inductive LiteralMarkov5GBRel : MvPolynomial (GenXY 5) ℕ → MvPolynomial (GenXY 5) ℕ → Prop
  | r1_mul_self (k : Fin 32) :
      LiteralMarkov5GBRel (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k))
        (MvPolynomial.X (GenXY.atom k))
  | r2_mul_ne (k j : Fin 32) (h : k ≠ j) :
      LiteralMarkov5GBRel (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) 0
  | r3_pos (i : Fin 5) :
      LiteralMarkov5GBRel (MvPolynomial.X (GenXY.pos i))
        (∑ j ∈ bitSetA 5 i, MvPolynomial.X (GenXY.atom j))
  | r4_comp (i : Fin 5) :
      LiteralMarkov5GBRel (MvPolynomial.X (GenXY.comp i))
        (∑ j ∈ bitSetAc 5 i, MvPolynomial.X (GenXY.atom j))
  | r5_sum_good :
      LiteralMarkov5GBRel (∑ j ∈ (Finset.univ \ literalK5), MvPolynomial.X (GenXY.atom j)) 1
  | r6_one_add_atom (k : Fin 32) :
      LiteralMarkov5GBRel (1 + MvPolynomial.X (GenXY.atom k)) 1
  | r7_one_add_one :
      LiteralMarkov5GBRel (1 + 1) 1
  | r8_bad (p : Fin 32) (hp : p ∈ literalK5) :
      LiteralMarkov5GBRel (MvPolynomial.X (GenXY.atom p)) 0

/-- Relation polynomials for the literal printed Theorem 4.1 set `literalK5`. -/
def literalMarkov5GBPolys (k : Type v) [Ring k] : Set (SemiringAlgebra k (GenXY 5)) :=
  relPolys k LiteralMarkov5GBRel

/-- **Formalization Note 2 (counterexample)**: Over any field `k`, the literal printed Theorem 4.1
relation set with `24 ∈ K₅^lit` generates a DIFFERENT ideal in `k Rig[X̃ ∪ Y]` from the defining
ideal of `k M₅[X]`: specifically `y₂₄ - θ` lies in `Id(R₅^lit)` but NOT in `Id(R₅^GB)`. -/
theorem literalK5_ideal_ne_markov5_ideal [Field k] :
    semiringIdeal (literalMarkov5GBPolys k) ≠ semiringIdeal (markovGBPolys k 5) := by
  intro heq
  let f24 : SemiringAlgebra k (GenXY 5) :=
    Finsupp.single (MvPolynomial.X (GenXY.atom (24 : Fin 32))) (1 : k) - Finsupp.single 0 1
  have hmem_lit : f24 ∈ semiringIdeal (literalMarkov5GBPolys k) :=
    mem_semiringIdeal_of_mem (mem_relPolys_iff.2 ⟨_, _,
      LiteralMarkov5GBRel.r8_bad 24 literalK5_discrepancy.1.1, rfl⟩)
  rw [heq] at hmem_lit
  let S : Set (Fin (2 ^ 5)) := { x | x ∉ markovBadSet 5 }
  let φ : MvPolynomial (GenXY 5) ℕ →+* BoolSetSemiring S := evalBoolSetOn S
  let Φ : SemiringAlgebra k (GenXY 5) →ₗ[k] (BoolSetSemiring S →₀ k) :=
    Finsupp.lmapDomain k k (φ : MvPolynomial (GenXY 5) ℕ → BoolSetSemiring S)
  have hker : semiringIdeal (markovGBPolys k 5) ≤ LinearMap.ker Φ := by
    rw [semiringIdeal_eq_span, Submodule.span_le]
    rintro _ ⟨r, hr, a, u, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hcomp : ∀ g : SemiringAlgebra k (GenXY 5),
        Φ (circAdd (monomialMul a g) u) =
          Finsupp.mapDomain (fun b : BoolSetSemiring S ↦ φ (MvPolynomial.monomial a 1) * b + φ u)
            (Φ g) := by
      intro g
      induction g using Finsupp.induction with
      | zero => simp
      | single_add w c g _ _ ih =>
        rw [monomialMul_add, circAdd_add, map_add, map_add, Finsupp.mapDomain_add, ih]
        congr 1
        simp only [Φ, monomialMul_single, circAdd_single, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, map_add, map_mul]
    rw [hcomp r]
    rcases mem_markovGBPolys_iff.1 hr with ⟨u', v', huv', rfl⟩
    have hΦr : Φ (Finsupp.single u' (1 : k) - Finsupp.single v' 1) = 0 := by
      rw [map_sub]
      simp only [Φ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [evalBoolSetOn_respects_markovGBRel huv', sub_self]
    rw [hΦr, Finsupp.mapDomain_zero]
  have hΦ24 : Φ f24 = 0 := LinearMap.mem_ker.1 (hker hmem_lit)
  have hne_val : φ (MvPolynomial.X (GenXY.atom (24 : Fin 32))) ≠ φ 0 := by
    intro h0
    have hset := congrArg BoolSetSemiring.toSet h0
    rw [evalBoolSetOn_X_atom, map_zero, BoolSetSemiring.toSet_zero] at hset
    have h24S : (24 : Fin 32) ∈ S := literalK5_discrepancy.1.2
    have hmem : (⟨24, h24S⟩ : S) ∈ (∅ : Set S) := by
      rw [← hset]; rfl
    exact hmem
  have hcoeff := congrArg (fun g : BoolSetSemiring S →₀ k ↦
    g (φ (MvPolynomial.X (GenXY.atom (24 : Fin 32))))) hΦ24
  simp only [f24, map_sub, Φ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_val,
    sub_zero, Finsupp.zero_apply] at hcoeff
  exact one_ne_zero hcoeff

/-! ### Boolean set isomorphism for `Mₙ[X]` and Remark 4.2 (reversibility) -/

/-- Canonical semiring isomorphism
`Mₙ[X] ≃+* BoolSetSemiring {k : Fin (2 ^ n) // k ∉ Kₙ}` for `n ≥ 1`. -/
noncomputable def markovSemiringEquivBoolSet {n : ℕ} (hn : 0 < n) :
    MarkovSemiring n ≃+* BoolSetSemiring { x : Fin (2 ^ n) | x ∉ markovBadSet n } := by
  classical
  let S : Set (Fin (2 ^ n)) := { x | x ∉ markovBadSet n }
  let φ : MvPolynomial (GenXY n) ℕ →+* BoolSetSemiring S := evalBoolSetOn S
  let toBool : (markovGBCon n).Quotient →+* BoolSetSemiring S :=
    (markovGBCon n).lift φ (by
      rw [markovGBCon, RingCon.ringConGen_le]
      intro u v huv
      exact evalBoolSetOn_respects_markovGBRel huv)
  have hbij : Function.Bijective toBool := by
    have hGS' : IsGroebnerShirshovBasis (paperMonomialOrder n) (relPolys ℚ (MarkovGBRel n)) := by
      simpa [markovGBPolys_eq] using theorem4_2_isGroebnerShirshovBasis (k := ℚ) n
    have hnf_bij := irr_bijective_to_quotient (k := ℚ) (paperMonomialOrder n) hGS'
    have hsurj : Function.Surjective (fun w : Irr (paperMonomialOrder n) (markovGBPolys ℚ n) ↦
        (markovGBCon n).mk' w.1) := by
      rw [markovGBPolys_eq, markovGBCon_eq_ringConGen]
      exact hnf_bij.2
    constructor
    · intro q₁ q₂ heq
      obtain ⟨w₁, rfl⟩ := hsurj q₁
      obtain ⟨w₂, rfl⟩ := hsurj q₂
      have hw₁ : w₁.1 ∈ normalFormSet n (markovGoodSet n) := by
        rw [← corollary4_2_normalForm (k := ℚ)]; exact w₁.2
      have hw₂ : w₂.1 ∈ normalFormSet n (markovGoodSet n) := by
        rw [← corollary4_2_normalForm (k := ℚ)]; exact w₂.2
      rw [mem_normalFormSet_iff] at hw₁ hw₂
      have hφ : φ w₁.1 = φ w₂.1 := by simpa [toBool] using heq
      have hw_eq : w₁.1 = w₂.1 := by
        rcases hw₁ with h1 | ⟨B₁, hB₁, h1⟩ <;> rcases hw₂ with h2 | ⟨B₂, hB₂, h2⟩
        · rw [h1, h2]
        · exfalso
          obtain ⟨j, hj_good, hj_notB⟩ : ∃ j ∈ markovGoodSet n, j ∉ B₂ := by
            by_contra hall; push Not at hall; exact hB₂.2 hall
          have hjS : j ∈ S := (Finset.mem_sdiff.1 hj_good).2
          rw [h1, h2, map_one, evalBoolSetOn_sum_atoms] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          rw [BoolSetSemiring.toSet_one] at hset
          dsimp only at hset
          have hmem : (⟨j, hjS⟩ : S) ∈ ({ x : S | x.1 ∈ B₂ } : Set S) := by
            rw [← hset]; exact Set.mem_univ _
          exact hj_notB hmem
        · exfalso
          obtain ⟨j, hj_good, hj_notB⟩ : ∃ j ∈ markovGoodSet n, j ∉ B₁ := by
            by_contra hall; push Not at hall; exact hB₁.2 hall
          have hjS : j ∈ S := (Finset.mem_sdiff.1 hj_good).2
          rw [h1, h2, map_one, evalBoolSetOn_sum_atoms] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          rw [BoolSetSemiring.toSet_one] at hset
          dsimp only at hset
          have hmem : (⟨j, hjS⟩ : S) ∈ ({ x : S | x.1 ∈ B₁ } : Set S) := by
            rw [hset]; exact Set.mem_univ _
          exact hj_notB hmem
        · rw [h1, h2, evalBoolSetOn_sum_atoms, evalBoolSetOn_sum_atoms] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          dsimp only at hset
          have hBeq : B₁ = B₂ := by
            ext j
            by_cases hjS : j ∈ S
            · have := congrArg (fun T : Set S ↦ (⟨j, hjS⟩ : S) ∈ T) hset
              simpa using this
            · have hj1 : j ∉ B₁ := fun hj ↦ hjS (Finset.mem_sdiff.1 (hB₁.1 hj)).2
              have hj2 : j ∉ B₂ := fun hj ↦ hjS (Finset.mem_sdiff.1 (hB₂.1 hj)).2
              simp [hj1, hj2]
          rw [h1, h2, hBeq]
      exact congrArg (markovGBCon n).mk' hw_eq
    · intro T
      let B : Finset (Fin (2 ^ n)) :=
        (markovGoodSet n).filter fun k ↦ ∃ hk : k ∈ S, (⟨k, hk⟩ : S) ∈ T.toSet
      refine ⟨(markovGBCon n).mk' (∑ k ∈ B, MvPolynomial.X (GenXY.atom k)), ?_⟩
      simp only [toBool, RingCon.lift_mk']
      rw [evalBoolSetOn_sum_atoms]
      ext x
      simp only [B, markovGoodSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hk, hmem⟩ ↦ hmem, fun hmem ↦ ⟨x.2, x.2, hmem⟩⟩
  exact (markovSemiringEquivGB hn).trans (RingEquiv.ofBijective toBool hbij)

/-- For `n ≥ 1`, `Mₙ[X]` is an idempotent complement semiring. -/
theorem markovSemiring_isIdempotentComplement {n : ℕ} (hn : 0 < n) :
    IsIdempotentComplementSemiring (MarkovSemiring n) where
  one_ne_zero h := by
    let e := markovSemiringEquivBoolSet hn
    have : Nonempty { x : Fin (2 ^ n) | x ∉ markovBadSet n } :=
      ⟨⟨⟨0, Nat.two_pow_pos n⟩, zero_notMem_markovBadSet n⟩⟩
    have h1 : (1 : BoolSetSemiring { x : Fin (2 ^ n) | x ∉ markovBadSet n }) = 0 := by
      simpa using congrArg e h
    exact IsIdempotentComplementSemiring.one_ne_zero h1
  exists_complement s := by
    let e := markovSemiringEquivBoolSet hn
    have : Nonempty { x : Fin (2 ^ n) | x ∉ markovBadSet n } :=
      ⟨⟨⟨0, Nat.two_pow_pos n⟩, zero_notMem_markovBadSet n⟩⟩
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := IsIdempotentComplementSemiring.exists_complement (e s)
    refine ⟨e.symm u, ?_, ?_, ?_, ?_⟩
    · apply e.injective; simpa using hu1
    · apply e.injective; simpa using hu2
    · apply e.injective; simpa using hu3
    · apply e.injective; simpa using hu4

/-- The `i`-th reversed Markov relation element
`(xₙ ∘ ⋯ ∘ x_{n-i}) · x_{n-i-1}ᶜ · x_{n-i-2}` in `S_c[X]`. -/
noncomputable def markovGenScRev (n : ℕ) (i : ℕ) (hi : i + 2 < n) : ScSemiring n :=
  (∑ j : Fin (i + 1), scEta n (⟨j.val, by omega⟩ : Fin n).rev) *
    scCompl n (⟨i + 1, by omega⟩ : Fin n).rev * scEta n (⟨i + 2, hi⟩ : Fin n).rev

/-- Generating relation for the reversed Markov chain congruence on `S_c[X]` (Remark 4.2). -/
inductive MarkovRelScRev (n : ℕ) : ScSemiring n → ScSemiring n → Prop
  | step (i : ℕ) (hi : i + 2 < n) : MarkovRelScRev n (markovGenScRev n i hi) 0

/-- Reversed Markov chain congruence on `S_c[X]` (Remark 4.2). -/
noncomputable def markovConRev (n : ℕ) : RingCon (ScSemiring n) :=
  ringConGen (MarkovRelScRev n)

/-- **Remark 4.2 (part 2)**: For `n ≥ 1`, the forward and reversed Markov congruences on `S_c[X]`
are equal (`markovCon n = markovConRev n`). -/
theorem remark4_2_markovCon_eq_rev {n : ℕ} (hn : 0 < n) :
    markovCon n = markovConRev n := by
  let e := scSemiringEquivBoolSet hn
  let sumFwd : ScSemiring n :=
    ∑ i : Fin (n - 2), markovGenSc n i.val (by omega)
  let sumRev : ScSemiring n :=
    ∑ i : Fin (n - 2), markovGenScRev n i.val (by omega)
  have hfwd_set : ∀ (i : ℕ) (hi : i + 2 < n),
      (e (markovGenSc n i hi)).toSet =
        { k : Fin (2 ^ n) |
          (∃ j : Fin (i + 1), k.val.testBit j.val = true) ∧
            k.val.testBit (i + 1) = false ∧ k.val.testBit (i + 2) = true } := by
    intro i hi
    ext k
    unfold markovGenSc
    simp only [e, map_mul, map_sum, BoolSetSemiring.toSet_mul, BoolSetSemiring.toSet_finset_sum,
      scSemiringEquivBoolSet_scEta, scSemiringEquivBoolSet_scCompl, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left, and_assoc]
  have hrev_set : ∀ (i : ℕ) (hi : i + 2 < n),
      (e (markovGenScRev n i hi)).toSet =
        { k : Fin (2 ^ n) |
          (∃ j : Fin (i + 1), k.val.testBit (n - 1 - j.val) = true) ∧
            k.val.testBit (n - 2 - i) = false ∧ k.val.testBit (n - 3 - i) = true } := by
    intro i hi
    ext k
    unfold markovGenScRev
    simp only [e, map_mul, map_sum, BoolSetSemiring.toSet_mul, BoolSetSemiring.toSet_finset_sum,
      scSemiringEquivBoolSet_scEta, scSemiringEquivBoolSet_scCompl, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left, Fin.val_rev,
      and_assoc]
    have h1 : n - (i + 1 + 1) = n - 2 - i := by omega
    have h2 : n - (i + 2 + 1) = n - 3 - i := by omega
    simp only [h1, h2]
    refine and_congr_left' (exists_congr fun j ↦ ?_)
    have h3 : n - (j.val + 1) = n - 1 - j.val := by omega
    rw [h3]
  have hsum_eq : sumFwd = sumRev := by
    apply e.injective
    ext k
    simp only [sumFwd, sumRev, map_sum, BoolSetSemiring.toSet_finset_sum, Set.mem_iUnion,
      Finset.mem_univ, exists_true_left, hfwd_set, hrev_set, Set.mem_ofPred_eq]
    have hK : k ∈ markovBadSet n ↔ k ∈ markovBadSetRev n := by
      rw [remark4_2_markovBadSet_eq_rev n]
    rw [mem_markovBadSet_iff, mem_markovBadSetRev_iff] at hK
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨j, hj, hrev⟩ := hK.1 ⟨i.val, by omega, h⟩
      exact ⟨⟨j, by omega⟩, hrev⟩
    · rintro ⟨i, h⟩
      obtain ⟨j, hj, hfwd⟩ := hK.2 ⟨i.val, by omega, h⟩
      exact ⟨⟨j, by omega⟩, hfwd⟩
  have hfwd_absorb : ∀ (i : ℕ) (hi : i + 2 < n),
      markovGenSc n i hi * sumFwd = markovGenSc n i hi := by
    intro i hi
    apply e.injective
    ext k
    simp only [sumFwd, map_mul, map_sum, BoolSetSemiring.toSet_mul,
      BoolSetSemiring.toSet_finset_sum, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨i, by omega⟩, h⟩⟩
  have hrev_absorb : ∀ (i : ℕ) (hi : i + 2 < n),
      markovGenScRev n i hi * sumRev = markovGenScRev n i hi := by
    intro i hi
    apply e.injective
    ext k
    simp only [sumRev, map_mul, map_sum, BoolSetSemiring.toSet_mul,
      BoolSetSemiring.toSet_finset_sum, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨i, by omega⟩, h⟩⟩
  apply le_antisymm
  · rw [markovCon_le]
    intro u v huv
    cases huv with
    | step i hi =>
      have hsum0 : (markovConRev n).mk' sumRev = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← map_zero (markovConRev n).mk']
        simpa [RingCon.coe_mk'] using
          (markovConRev n).eq.2 (RingConGen.Rel.of _ _ (MarkovRelScRev.step j.val (by omega)))
      have hmk : (markovConRev n).mk' (markovGenSc n i hi) = 0 := by
        rw [← hfwd_absorb i hi, hsum_eq, map_mul, hsum0, mul_zero]
      exact (markovConRev n).eq.1 (by simpa [RingCon.coe_mk'] using hmk)
  · rw [markovConRev, RingCon.ringConGen_le]
    intro u v huv
    cases huv with
    | step i hi =>
      have hsum0 : (markovCon n).mk' sumFwd = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← map_zero (markovCon n).mk']
        simpa [RingCon.coe_mk'] using
          (markovCon n).eq.2 (markovCon_of (MarkovRelSc.step j.val (by omega)))
      have hmk : (markovCon n).mk' (markovGenScRev n i hi) = 0 := by
        rw [← hrev_absorb i hi, ← hsum_eq, map_mul, hsum0, mul_zero]
      exact (markovCon n).eq.1 (by simpa [RingCon.coe_mk'] using hmk)

/-- **Remark 4.2 (part 3)**: In any idempotent complement semiring `S`, `x₁ → x₂ → ⋯ → xₙ` is a
Markov chain if and only if the reversed tuple `xₙ → x_{n-1} → ⋯ → x₁` is a Markov chain. -/
theorem remark4_2_isMarkovChain_iff_rev {n : ℕ} {S : Type u} [CommSemiring S]
    [IsIdempotentComplementSemiring S] (x : Fin n → S) :
    IsMarkovChain x ↔ IsMarkovChain (fun i : Fin n ↦ x i.rev) := by
  by_cases hn : n = 0
  · subst hn
    constructor <;> intro _ i hi <;> omega
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨φ, hφ_eta, _⟩ := remark3_5_universal x
  have hφ_compl : ∀ i : Fin n, φ (scCompl n i) = semiringCompl (x i) := fun i ↦ by
    apply semiringCompl_eq_of
    · rw [← hφ_eta i, ← map_mul, scEta_mul_scCompl, map_zero]
    · rw [← hφ_eta i, ← map_add, scEta_add_scCompl, map_one]
  have hker_fwd : IsMarkovChain x ↔ markovCon n ≤ RingCon.ker φ := by
    rw [markovCon_le]
    constructor
    · intro h u v huv
      cases huv with
      | step i hi =>
        rw [RingCon.ker_apply, map_zero]
        unfold markovGenSc
        simp only [map_mul, map_sum, hφ_eta, hφ_compl]
        exact h i hi
    · intro h i hi
      have h0 := h _ _ (MarkovRelSc.step i hi)
      rw [RingCon.ker_apply, map_zero] at h0
      unfold markovGenSc at h0
      simp only [map_mul, map_sum, hφ_eta, hφ_compl] at h0
      exact h0
  have hker_rev : IsMarkovChain (fun i : Fin n ↦ x i.rev) ↔ markovConRev n ≤ RingCon.ker φ := by
    rw [markovConRev, RingCon.ringConGen_le]
    constructor
    · intro h u v huv
      cases huv with
      | step i hi =>
        rw [RingCon.ker_apply, map_zero]
        unfold markovGenScRev
        simp only [map_mul, map_sum, hφ_eta, hφ_compl]
        exact h i hi
    · intro h i hi
      have h0 := h _ _ (MarkovRelScRev.step i hi)
      rw [RingCon.ker_apply, map_zero] at h0
      unfold markovGenScRev at h0
      simp only [map_mul, map_sum, hφ_eta, hφ_compl] at h0
      exact h0
  rw [hker_fwd, hker_rev, remark4_2_markovCon_eq_rev hpos]

/-- Joint non-vacuity witness for Section 4: for `n = 5` over `ℚ`, `M₅[X]` is a nontrivial
idempotent complement semiring in which `x₁ → ⋯ → x₅` and `x₅ → ⋯ → x₁` are Markov chains,
`R₅^GB` is a Gröbner-Shirshov basis, and the printed `K₅` counterexample holds. -/
theorem section4_nonvacuity_witness :
    ∃ _ : IsIdempotentComplementSemiring (MarkovSemiring 5),
      IsMarkovChain (markovEta 5) ∧
      IsMarkovChain (fun i : Fin 5 ↦ markovEta 5 i.rev) ∧
      IsGroebnerShirshovBasis (paperMonomialOrder 5) (markovGBPolys ℚ 5) ∧
      semiringIdeal (literalMarkov5GBPolys ℚ) ≠ semiringIdeal (markovGBPolys ℚ 5) := by
  have instM : IsIdempotentComplementSemiring (MarkovSemiring 5) :=
    markovSemiring_isIdempotentComplement (by omega)
  have hmc : IsMarkovChain (markovEta 5) := by
    intro i hi
    have hcompl : semiringCompl (markovEta 5 ⟨i + 1, by omega⟩) =
        (markovCon 5).mk' (scCompl 5 ⟨i + 1, by omega⟩) := by
      apply (semiringCompl_eq_of ?_ ?_).symm
      · rw [markovEta, ← map_mul, scEta_mul_scCompl, map_zero]
      · rw [markovEta, ← map_add, scEta_add_scCompl, map_one]
    rw [hcompl]
    change (∑ j : Fin (i + 1), (markovCon 5).mk' (scEta 5 ⟨j.val, by omega⟩)) *
      (markovCon 5).mk' (scCompl 5 ⟨i + 1, by omega⟩) *
      (markovCon 5).mk' (scEta 5 ⟨i + 2, hi⟩) = 0
    rw [← map_sum, ← map_mul, ← map_mul, ← map_zero (markovCon 5).mk']
    change (markovCon 5).mk' (markovGenSc 5 i hi) = (markovCon 5).mk' 0
    simpa only [RingCon.coe_mk'] using (markovCon 5).eq.2 (markovCon_of (MarkovRelSc.step i hi))
  exact ⟨instM, hmc, (remark4_2_isMarkovChain_iff_rev (markovEta 5)).1 hmc,
    theorem4_1_markov5_isGroebnerShirshovBasis (k := ℚ),
    literalK5_ideal_ne_markov5_ideal (k := ℚ)⟩

end Papers.arxiv_2401_05731
