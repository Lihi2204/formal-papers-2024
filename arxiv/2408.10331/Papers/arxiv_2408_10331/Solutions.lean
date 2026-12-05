module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2408_10331.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Relabeling Predicates, Sicherman Dice Benchmark, and Cyclotomic UFD Factorization

This module defines the relabeling and solution-die predicates (`IsRelabeling`,
`IsSolutionDieFor`, `IsSolutionDie`, `IsTwoDicePair`, `IsHeteroTwoDicePair`), validates them on
Sicherman dice (`sichermanDie1`, `sichermanDie2`), and proves the unique cyclotomic factorization
theorem over `ℤ[X]` for products of dice generating polynomials in Lean with standard axioms,
following Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling
using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

## Main declarations

* `Papers.arxiv_2408_10331.IsRelabeling`, `Papers.arxiv_2408_10331.IsSolutionDieFor`,
  `Papers.arxiv_2408_10331.IsSolutionDie`, `Papers.arxiv_2408_10331.IsTwoDicePair`,
  `Papers.arxiv_2408_10331.IsHeteroTwoDicePair`: relabeling and solution predicates for general
  `n`-dice, homogeneous two-dice, and heterogeneous two-dice problems.
* `Papers.arxiv_2408_10331.sichermanDie1`, `Papers.arxiv_2408_10331.sichermanDie2`,
  `Papers.arxiv_2408_10331.isTwoDicePair_sicherman`: Sicherman dice non-vacuity benchmark.
* `Papers.arxiv_2408_10331.cyclotomic_int_injective`,
  `Papers.arxiv_2408_10331.prod_cyclotomic_pow_injective`: injectivity of cyclotomic
  polynomials and uniqueness of cyclotomic exponent vectors in `ℤ[X]`.
* `Papers.arxiv_2408_10331.genPoly_list_prod_eq_cyclotomic_factorization`,
  `Papers.arxiv_2408_10331.genPoly_mul_eq_cyclotomic_factorization`: unique factorization of
  products of dice generating polynomials into `X` and cyclotomic factors over `ℤ[X]`.

## Source correspondence

* Section 1 (Sicherman example): `sichermanDie1`, `sichermanDie2`, `isTwoDicePair_sicherman`,
  `sichermanDie1_ne_standardDie`.
* Section 2: `IsRelabeling`, `IsSolutionDieFor`, `IsSolutionDie`,
  `IsTwoDicePair`, `IsHeteroTwoDicePair`.
* Section 3: `cyclotomic_int_injective`, `prod_cyclotomic_pow_injective`,
  `genPoly_list_prod_eq_cyclotomic_factorization`, `genPoly_mul_eq_cyclotomic_factorization`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Solution and Relabeling Predicates, and Sicherman Benchmark -/

/-- A multiset `S` of dice is a valid relabeling of `n` standard `m`-sided dice when `S` consists
of `n` dice each of size `m` whose roll-sum frequencies match `n` standard `m`-sided dice. -/
def IsRelabeling (n m : ℕ) (S : Multiset Die) : Prop :=
  S.card = n ∧ (∀ D ∈ S, D.size = m) ∧ SameSumFreq S (Multiset.replicate n (standardDie m))

theorem isRelabeling_def (n m : ℕ) (S : Multiset Die) :
    IsRelabeling n m S =
      (S.card = n ∧ (∀ D ∈ S, D.size = m) ∧
        SameSumFreq S (Multiset.replicate n (standardDie m))) := by rfl

/-- The `n`-element multiset of standard `m`-sided dice is trivially a valid relabeling. -/
theorem isRelabeling_replicate_standardDie (n m : ℕ) :
    IsRelabeling n m (Multiset.replicate n (standardDie m)) := by
  refine ⟨Multiset.card_replicate n _, fun D hD ↦ ?_, SameSumFreq.refl _⟩
  rw [Multiset.eq_of_mem_replicate hD, size_standardDie]

/-- A die `D` is a solution die for `(n, m)` when it belongs to some valid `n`-dice relabeling of
size-`m` dice. -/
def IsSolutionDieFor (n m : ℕ) (D : Die) : Prop :=
  ∃ S : Multiset Die, IsRelabeling n m S ∧ D ∈ S

theorem isSolutionDieFor_def (n m : ℕ) (D : Die) :
    IsSolutionDieFor n m D = ∃ S : Multiset Die, IsRelabeling n m S ∧ D ∈ S := by rfl

/-- The standard `m`-sided die is a solution die for `(n, m)` whenever `n ≥ 1`. -/
theorem isSolutionDieFor_standardDie {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsSolutionDieFor n m (standardDie m) :=
  ⟨Multiset.replicate n (standardDie m), isRelabeling_replicate_standardDie n m,
    Multiset.mem_replicate.mpr ⟨by lia, rfl⟩⟩

/-- List-of-dice reformulation of `IsSolutionDieFor` via equality of the product of generating
polynomials with `freqPoly n m`. -/
theorem isSolutionDieFor_iff_list_genPoly {n m : ℕ} {D : Die} :
    IsSolutionDieFor n m D ↔
      ∃ L : List Die, L.length = n ∧ (∀ E ∈ L, E.size = m) ∧ D ∈ L ∧
        (L.map Die.genPoly).prod = freqPoly n m := by
  refine ⟨fun ⟨S, ⟨hcard, hsize, hfreq⟩, hD⟩ ↦ ?_, fun ⟨L, hlen, hsize, hD, hprod⟩ ↦ ?_⟩
  · rw [sameSumFreq_iff_prod_genPoly_eq, prod_genPoly_replicate_standardDie] at hfreq
    induction S using Multiset.induction_on generalizing n with
    | empty => cases hD
    | cons A T _ =>
      obtain ⟨L₀, rfl⟩ := Quotient.exists_rep T; exact ⟨A :: L₀, hcard, hsize, hD, hfreq⟩
  · refine ⟨(L : Multiset Die), ⟨hlen, hsize, ?_⟩, hD⟩
    rw [sameSumFreq_iff_prod_genPoly_eq, prod_genPoly_replicate_standardDie]; exact hprod

/-- Characterization of a solution die for `2` dice of size `m` in terms of a partner die `E`. -/
theorem isSolutionDieFor_two_iff {m : ℕ} {D : Die} :
    IsSolutionDieFor 2 m D ↔
      D.size = m ∧ ∃ E : Die, E.size = m ∧ SamePairSumFreq D E (standardDie m) (standardDie m) := by
  have hrep : Multiset.replicate 2 (standardDie m) = {standardDie m, standardDie m} := rfl
  refine ⟨fun ⟨S, ⟨hcard, hsize, hfreq⟩, hD⟩ ↦ ?_, fun ⟨hDsize, E, hEsize, hfreq⟩ ↦ ?_⟩
  · obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hD
    rw [Multiset.card_cons, Nat.add_right_cancel_iff, Multiset.card_eq_one] at hcard
    rcases hcard with ⟨E, rfl⟩
    rw [← Multiset.insert_eq_cons, hrep, sameSumFreq_pair_iff] at hfreq
    exact ⟨hsize D (by simp), E, hsize E (by simp), hfreq⟩
  · refine ⟨{D, E}, ⟨by simp, ?_, ?_⟩, by simp⟩
    · intro X hX
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    · rwa [hrep, sameSumFreq_pair_iff]

/-- A die `D` is a solution die of size `m` when it is a solution die for some `n ≥ 1`. -/
def IsSolutionDie (m : ℕ) (D : Die) : Prop := ∃ n ≥ 1, IsSolutionDieFor n m D

theorem isSolutionDie_def (m : ℕ) (D : Die) :
    IsSolutionDie m D = ∃ n ≥ 1, IsSolutionDieFor n m D := by rfl

/-- An unordered pair of dice `P : Sym2 Die` is a two-dice relabeling of size `m` when both dice
have size `m` and match the sum frequencies of two standard `m`-sided dice. -/
def IsTwoDicePair (m : ℕ) (P : Sym2 Die) : Prop :=
  ∃ D₁ D₂ : Die, P = s(D₁, D₂) ∧ D₁.size = m ∧ D₂.size = m ∧
    SamePairSumFreq D₁ D₂ (standardDie m) (standardDie m)

theorem isTwoDicePair_def (m : ℕ) (P : Sym2 Die) :
    IsTwoDicePair m P =
      ∃ D₁ D₂ : Die, P = s(D₁, D₂) ∧ D₁.size = m ∧ D₂.size = m ∧
        SamePairSumFreq D₁ D₂ (standardDie m) (standardDie m) := by rfl

@[simp] theorem isTwoDicePair_mk_iff {m : ℕ} {D₁ D₂ : Die} :
    IsTwoDicePair m s(D₁, D₂) ↔
      D₁.size = m ∧ D₂.size = m ∧ SamePairSumFreq D₁ D₂ (standardDie m) (standardDie m) := by
  refine ⟨fun ⟨A, B, hEq, hA, hB, hfreq⟩ ↦ ?_, fun ⟨h₁, h₂, hfreq⟩ ↦ ⟨D₁, D₂, rfl, h₁, h₂, hfreq⟩⟩
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hA, hB, hfreq⟩
  · exact ⟨hB, hA, (samePairSumFreq_comm_left _ _ _ _).mp hfreq⟩

/-- Two standard `m`-sided dice form a valid size-`m` two-dice pair. -/
theorem isTwoDicePair_standardDie (m : ℕ) :
    IsTwoDicePair m s(standardDie m, standardDie m) := by simp [SamePairSumFreq.refl]

/-- An unordered pair of dice `P : Sym2 Die` is a relabeling of standard dice of sizes `m₁` and
`m₂` when its two dice have sizes `m₁` and `m₂` and match their sum frequencies. -/
def IsHeteroTwoDicePair (m₁ m₂ : ℕ) (P : Sym2 Die) : Prop :=
  ∃ D₁ D₂ : Die, P = s(D₁, D₂) ∧ D₁.size = m₁ ∧ D₂.size = m₂ ∧
    SamePairSumFreq D₁ D₂ (standardDie m₁) (standardDie m₂)

theorem isHeteroTwoDicePair_def (m₁ m₂ : ℕ) (P : Sym2 Die) :
    IsHeteroTwoDicePair m₁ m₂ P =
      ∃ D₁ D₂ : Die, P = s(D₁, D₂) ∧ D₁.size = m₁ ∧ D₂.size = m₂ ∧
        SamePairSumFreq D₁ D₂ (standardDie m₁) (standardDie m₂) := by rfl

@[simp] theorem isHeteroTwoDicePair_mk_iff {m₁ m₂ : ℕ} {D₁ D₂ : Die} :
    IsHeteroTwoDicePair m₁ m₂ s(D₁, D₂) ↔
      ((D₁.size = m₁ ∧ D₂.size = m₂) ∨ (D₁.size = m₂ ∧ D₂.size = m₁)) ∧
        SamePairSumFreq D₁ D₂ (standardDie m₁) (standardDie m₂) := by
  refine ⟨fun ⟨A, B, hEq, hA, hB, hfreq⟩ ↦ ?_, fun ⟨hsz, hfreq⟩ ↦ ?_⟩
  · rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨hA, hB⟩, hfreq⟩
    · exact ⟨Or.inr ⟨hB, hA⟩, (samePairSumFreq_comm_left _ _ _ _).mp hfreq⟩
  · rcases hsz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨D₁, D₂, rfl, h₁, h₂, hfreq⟩
    · exact ⟨D₂, D₁, Sym2.eq_swap, h₂, h₁, (samePairSumFreq_comm_left _ _ _ _).mp hfreq⟩

@[simp] theorem isHeteroTwoDicePair_self_iff {m : ℕ} {P : Sym2 Die} :
    IsHeteroTwoDicePair m m P ↔ IsTwoDicePair m P := by rfl

/-- The first Sicherman six-sided die, with face labels `{1, 2, 2, 3, 3, 4}`. -/
def sichermanDie1 : Die where
  faces := {1, 2, 2, 3, 3, 4}
  faces_pos l hl := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The second Sicherman six-sided die, with face labels `{1, 3, 4, 5, 6, 8}`. -/
def sichermanDie2 : Die where
  faces := {1, 3, 4, 5, 6, 8}
  faces_pos l hl := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

@[simp] theorem faces_sichermanDie1 : sichermanDie1.faces = {1, 2, 2, 3, 3, 4} := by rfl

@[simp] theorem faces_sichermanDie2 : sichermanDie2.faces = {1, 3, 4, 5, 6, 8} := by rfl

@[simp] theorem size_sichermanDie1 : sichermanDie1.size = 6 := by
  rw [← Die.card_faces]; decide

@[simp] theorem size_sichermanDie2 : sichermanDie2.size = 6 := by
  rw [← Die.card_faces]; decide

/-- The Sicherman dice `{1, 2, 2, 3, 3, 4}` and `{1, 3, 4, 5, 6, 8}` form a valid size-`6` two-dice
relabeling matching two standard six-sided dice. -/
theorem isTwoDicePair_sicherman : IsTwoDicePair 6 s(sichermanDie1, sichermanDie2) := by
  rw [isTwoDicePair_mk_iff]
  refine ⟨size_sichermanDie1, size_sichermanDie2, ?_⟩
  rw [samePairSumFreq_iff_mul_genPoly_eq]
  have h1 : sichermanDie1.genPoly =
      Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    simp [Die.genPoly_def, sichermanDie1, Multiset.insert_eq_cons]; ring
  have h2 : sichermanDie2.genPoly =
      Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 +
        Polynomial.X ^ 6 + Polynomial.X ^ 8 := by
    simp [Die.genPoly_def, sichermanDie2, Multiset.insert_eq_cons]; ring
  have h6 : (standardDie 6).genPoly =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [genPoly_standardDie_eq_X_mul_geom_sum]; simp [Finset.sum_range_succ]; ring
  rw [h1, h2, h6]; ring

/-- The first Sicherman die is distinct from the standard six-sided die. -/
theorem sichermanDie1_ne_standardDie : sichermanDie1 ≠ standardDie 6 := by
  intro h
  have hc := congrArg (fun D : Die ↦ D.faces.count 2) h
  have hL : sichermanDie1.faces.count 2 = 2 := by decide
  have hR : (standardDie 6).faces.count 2 = 1 := by rw [count_faces_standardDie]; decide
  lia

/-! ### 2. UFD Cyclotomic Factorization Engine -/

/-- Cyclotomic polynomials `Φ_a` and `Φ_b` over `ℤ` for positive indices `a, b > 0` coincide only
when `a = b`. -/
theorem cyclotomic_int_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Polynomial.cyclotomic a ℤ = Polynomial.cyclotomic b ℤ) : a = b := by
  have hC : Polynomial.cyclotomic a ℂ = Polynomial.cyclotomic b ℂ := by
    rw [← Polynomial.map_cyclotomic_int a ℂ, ← Polynomial.map_cyclotomic_int b ℂ, h]
  have hprim := Complex.isPrimitiveRoot_exp a ha.ne'
  have : NeZero (a : ℂ) := ⟨Nat.cast_ne_zero.mpr ha.ne'⟩
  have : NeZero (b : ℂ) := ⟨Nat.cast_ne_zero.mpr hb.ne'⟩
  have hroot : (Polynomial.cyclotomic b ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / a)) := by
    rw [← hC, Polynomial.isRoot_cyclotomic_iff]; exact hprim
  rw [Polynomial.isRoot_cyclotomic_iff] at hroot
  exact hprim.eq_orderOf.trans hroot.eq_orderOf.symm

private lemma associated_iff_eq_of_monic_int {P Q : Polynomial ℤ} (hP : P.Monic) (hQ : Q.Monic) :
    Associated P Q ↔ P = Q := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h ▸ Associated.refl P⟩
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hdeg : P.natDegree = Q.natDegree := by
    rw [← hu, ← hru]; rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  have hlead := congrArg (fun f : Polynomial ℤ ↦ f.coeff P.natDegree) hu
  rw [← hru, Polynomial.coeff_mul_C, hP.coeff_natDegree, one_mul, hdeg,
    hQ.coeff_natDegree] at hlead
  subst hlead; simpa [← hru] using hu

private lemma prime_dvd_finset_prod {ι : Type*} {p : Polynomial ℤ} (hp : Prime p) {s : Finset ι}
    {f : ι → Polynomial ℤ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exfalso; exact hp.not_isUnit (isUnit_iff_dvd_one.mpr hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma normalizedFactors_count_cyclotomic_prod {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d)
    (c : ℕ → ℕ) {d : ℕ} (hd : d ∈ S) :
    (UniqueFactorizationMonoid.normalizedFactors
      (∏ i ∈ S, Polynomial.cyclotomic i ℤ ^ c i)).count
        (normalize (Polynomial.cyclotomic d ℤ)) = c d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hd
  | insert a s ha ih =>
    have ha_pos : 0 < a := hS a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < i := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hne_a : Polynomial.cyclotomic a ℤ ^ c a ≠ 0 :=
      pow_ne_zero _ (Polynomial.cyclotomic_ne_zero a ℤ)
    have hne_s : (∏ i ∈ s, Polynomial.cyclotomic i ℤ ^ c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero i ℤ)
    rw [Finset.prod_insert ha, UniqueFactorizationMonoid.normalizedFactors_mul hne_a hne_s,
      Multiset.count_add, (Polynomial.cyclotomic.irreducible ha_pos).normalizedFactors_pow,
      Multiset.count_replicate]
    rcases Finset.mem_insert.mp hd with rfl | hds
    · have hnot : normalize (Polynomial.cyclotomic d ℤ) ∉
          UniqueFactorizationMonoid.normalizedFactors
            (∏ i ∈ s, Polynomial.cyclotomic i ℤ ^ c i) := by
        intro hmem
        have hdvd : Polynomial.cyclotomic d ℤ ∣ ∏ i ∈ s, Polynomial.cyclotomic i ℤ ^ c i :=
          (normalize_associated _).symm.dvd.trans
            (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (Polynomial.cyclotomic.irreducible ha_pos)
        obtain ⟨b, hb, hbdvd⟩ := prime_dvd_finset_prod hprime hdvd
        have hb_pos : 0 < b := hs_pos b hb
        have hassoc := Irreducible.associated_of_dvd
          (Polynomial.cyclotomic.irreducible ha_pos)
          (Polynomial.cyclotomic.irreducible hb_pos) (hprime.dvd_of_dvd_pow hbdvd)
        have hdb := cyclotomic_int_injective ha_pos hb_pos
          ((associated_iff_eq_of_monic_int (Polynomial.cyclotomic.monic d ℤ)
            (Polynomial.cyclotomic.monic b ℤ)).mp hassoc)
        exact ha (hdb ▸ hb)
      rw [Multiset.count_eq_zero.mpr hnot]; simp
    · have hne_norm : normalize (Polynomial.cyclotomic a ℤ) ≠
          normalize (Polynomial.cyclotomic d ℤ) := by
        intro heq
        have hassoc : Associated (Polynomial.cyclotomic a ℤ) (Polynomial.cyclotomic d ℤ) :=
          normalize_eq_normalize_iff_associated.mp heq
        have hda := cyclotomic_int_injective ha_pos (hs_pos d hds)
          ((associated_iff_eq_of_monic_int (Polynomial.cyclotomic.monic a ℤ)
            (Polynomial.cyclotomic.monic d ℤ)).mp hassoc)
        exact ha (hda ▸ hds)
      rw [ih hs_pos hds, ite_eq_right hne_norm]; simp

/-- Uniqueness of cyclotomic exponents in `ℤ[X]`: if `∏_{d ∈ S} Φ_d^{c₁(d)} = ∏_{d ∈ S} Φ_d^{c₂(d)}`
with all `d ∈ S` positive, then `c₁ d = c₂ d` for every `d ∈ S`. -/
theorem prod_cyclotomic_pow_injective {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d) {c₁ c₂ : ℕ → ℕ}
    (h : ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c₁ d =
      ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c₂ d) :
    ∀ d ∈ S, c₁ d = c₂ d := by
  intro d hd
  rw [← normalizedFactors_count_cyclotomic_prod hS c₁ hd,
    ← normalizedFactors_count_cyclotomic_prod hS c₂ hd, h]

private lemma monic_of_dvd_prod_cyclotomic_of_eval_one_nonneg {S : Finset ℕ}
    (hS : ∀ d ∈ S, 1 < d) {e : ℕ → ℕ} {Q : Polynomial ℤ}
    (hdvd : Q ∣ ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) (hQ1 : 0 ≤ Q.eval 1) :
    ∃ c : ℕ → ℕ, (∀ d ∈ S, c d ≤ e d) ∧
      Q = ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d := by
  classical
  have hprod_ne : (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℤ)
  have hQ_ne : Q ≠ 0 := ne_zero_of_dvd_ne_zero hprod_ne hdvd
  have hS_pos : ∀ d ∈ S, 0 < d := fun d hd ↦ Nat.zero_lt_of_lt (hS d hd)
  let c : ℕ → ℕ := fun d ↦
    (UniqueFactorizationMonoid.normalizedFactors Q).count
      (normalize (Polynomial.cyclotomic d ℤ))
  have hc_le : ∀ d ∈ S, c d ≤ e d := by
    intro d hd
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hQ_ne hprod_ne).mp hdvd
    have hcnt := Multiset.le_iff_count.mp hle (normalize (Polynomial.cyclotomic d ℤ))
    rwa [normalizedFactors_count_cyclotomic_prod hS_pos e hd] at hcnt
  have hmem_S : ∀ {p : Polynomial ℤ}, Irreducible p → normalize p = p →
      (p ∣ ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d ∨
        p ∣ ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) →
      ∃ d ∈ S, p = normalize (Polynomial.cyclotomic d ℤ) := by
    intro p hp_irr hp_norm hdvd_either
    have hp_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    obtain ⟨d, hdS, hpd⟩ : ∃ d ∈ S, p ∣ Polynomial.cyclotomic d ℤ := by
      rcases hdvd_either with h1 | h2
      · obtain ⟨d, hdS, hpd⟩ := prime_dvd_finset_prod hp_prime h1
        exact ⟨d, hdS, hp_prime.dvd_of_dvd_pow hpd⟩
      · obtain ⟨d, hdS, hpd⟩ := prime_dvd_finset_prod hp_prime h2
        exact ⟨d, hdS, hp_prime.dvd_of_dvd_pow hpd⟩
    have hassoc := Irreducible.associated_of_dvd hp_irr
      (Polynomial.cyclotomic.irreducible (hS_pos d hdS)) hpd
    exact ⟨d, hdS, by rw [← hp_norm, normalize_eq_normalize_iff_associated]; exact hassoc⟩
  have hnf_eq : UniqueFactorizationMonoid.normalizedFactors Q =
      UniqueFactorizationMonoid.normalizedFactors
        (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d) := by
    ext p
    by_cases hp : ∃ d ∈ S, p = normalize (Polynomial.cyclotomic d ℤ)
    · rcases hp with ⟨d, hdS, rfl⟩
      exact (normalizedFactors_count_cyclotomic_prod hS_pos c hdS).symm
    · have h1 : (UniqueFactorizationMonoid.normalizedFactors Q).count p = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hp <|
          hmem_S (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem)
            (UniqueFactorizationMonoid.normalize_normalized_factor p hmem)
            (Or.inr ((UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem).trans hdvd))
      have h2 : (UniqueFactorizationMonoid.normalizedFactors
          (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d)).count p = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hp <|
          hmem_S (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem)
            (UniqueFactorizationMonoid.normalize_normalized_factor p hmem)
            (Or.inl (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem))
      rw [h1, h2]
  have hprod_c_ne : (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℤ)
  have hassoc_Q : Associated Q (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d) :=
    (UniqueFactorizationMonoid.prod_normalizedFactors hQ_ne).symm.trans
      (hnf_eq ▸ UniqueFactorizationMonoid.prod_normalizedFactors hprod_c_ne)
  obtain ⟨u, hu⟩ := hassoc_Q.symm
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hpos_prod : 0 < (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d).eval 1 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun d hd ↦ ?_
    rw [Polynomial.eval_pow]; refine pow_pos ?_ _
    have hd2 : 2 ≤ d := hS d hd
    rcases eq_or_lt_of_le hd2 with rfl | hd3
    · simp
    · exact Polynomial.cyclotomic_pos hd3 (1 : ℤ)
  have heval := congrArg (Polynomial.eval 1) hu
  rw [Polynomial.eval_mul, ← hru, Polynomial.eval_C] at heval
  have hr_eq : r = 1 := by
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · rfl
    · exfalso; linarith
  refine ⟨c, hc_le, ?_⟩; rw [← hu, ← hru, hr_eq, Polynomial.C_1, mul_one]

/-- Unique cyclotomic factorization of a product of dice generating polynomials in `ℤ[X]`:
if `(L.map Die.genPoly).prod = X^{L.length} * ∏_{d ∈ S} Φ_d^{e(d)}` with `1 < d` for all `d ∈ S`,
then each die `L.get r` has generating polynomial `X * ∏_{d ∈ S} Φ_d^{c(r, d)}` with exponent sums
`∑_r c(r, d) = e d`. -/
theorem genPoly_list_prod_eq_cyclotomic_factorization {S : Finset ℕ} (hS : ∀ d ∈ S, 1 < d)
    {e : ℕ → ℕ} {L : List Die}
    (hprod : (L.map Die.genPoly).prod =
      Polynomial.X ^ L.length * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) :
    ∃ c : Fin L.length → ℕ → ℕ,
      (∀ r : Fin L.length,
        (L.get r).genPoly = Polynomial.X * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c r d) ∧
      (∀ d ∈ S, (∑ r : Fin L.length, c r d) = e d) := by
  have hS_pos : ∀ d ∈ S, 0 < d := fun d hd ↦ Nat.zero_lt_of_lt (hS d hd)
  have hquot : ∃ Q : Fin L.length → Polynomial ℤ,
      (∀ r : Fin L.length, (L.get r).genPoly = Polynomial.X * Q r ∧ IsNonnegPoly (Q r)) ∧
      (∏ r : Fin L.length, Q r) = ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
    induction L with
    | nil => refine ⟨Fin.elim0, fun r ↦ Fin.elim0 r, ?_⟩; simpa using hprod
    | cons D L _ =>
      obtain ⟨Q₀, hQ₀⟩ := (isDiePoly_genPoly D).X_dvd
      have hQ₀_nonneg : IsNonnegPoly Q₀ := isDiePoly_X_mul_iff.mp (hQ₀ ▸ isDiePoly_genPoly D)
      have hList : ∀ r : Fin L.length, ∃ q, (L.get r).genPoly = Polynomial.X * q :=
        fun r ↦ (isDiePoly_genPoly (L.get r)).X_dvd
      choose q hq using hList
      have hprodL : (L.map Die.genPoly).prod =
          Polynomial.X ^ L.length * ∏ r : Fin L.length, q r := by
        conv_lhs => rw [← List.ofFn_get L]
        rw [List.map_ofFn, List.prod_ofFn]
        simp_rw [Function.comp_def, hq, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rw [List.map_cons, List.prod_cons, List.length_cons, hQ₀, hprodL] at hprod
      have hcancel : Q₀ * ∏ r : Fin L.length, q r =
          ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
        apply mul_left_cancel₀ (pow_ne_zero (L.length + 1) (Polynomial.X_ne_zero (R := ℤ)))
        calc
          Polynomial.X ^ (L.length + 1) * (Q₀ * ∏ r : Fin L.length, q r) =
              (Polynomial.X * Q₀) * (Polynomial.X ^ L.length * ∏ r : Fin L.length, q r) := by
            rw [pow_succ']; ring
          _ = Polynomial.X ^ (L.length + 1) * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := hprod
      refine ⟨Fin.cons Q₀ q, fun r ↦ ?_, by simpa [Fin.prod_univ_succ] using hcancel⟩
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · exact ⟨hQ₀, hQ₀_nonneg⟩
      · exact ⟨hq i, isDiePoly_X_mul_iff.mp (hq i ▸ isDiePoly_genPoly (L.get i))⟩
  obtain ⟨Q, hQ_spec, hQ_prod⟩ := hquot
  have hQ_fac : ∀ r : Fin L.length, ∃ c : ℕ → ℕ,
      Q r = ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c d := by
    intro r
    have hdvd : Q r ∣ ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
      rw [← hQ_prod]; exact Finset.dvd_prod_of_mem Q (Finset.mem_univ r)
    obtain ⟨c, _, hc⟩ := monic_of_dvd_prod_cyclotomic_of_eval_one_nonneg hS hdvd
      (hQ_spec r).2.eval_one_nonneg
    exact ⟨c, hc⟩
  choose c hc using hQ_fac
  refine ⟨c, fun r ↦ by rw [(hQ_spec r).1, hc r], ?_⟩
  apply prod_cyclotomic_pow_injective hS_pos
  rw [← hQ_prod]; simp_rw [hc]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun d _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm

/-- Two-dice specialization of `genPoly_list_prod_eq_cyclotomic_factorization`. -/
theorem genPoly_mul_eq_cyclotomic_factorization {S : Finset ℕ} (hS : ∀ d ∈ S, 1 < d)
    {e : ℕ → ℕ} {D₁ D₂ : Die}
    (hprod : D₁.genPoly * D₂.genPoly =
      Polynomial.X ^ 2 * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) :
    ∃ c₁ c₂ : ℕ → ℕ,
      D₁.genPoly = Polynomial.X * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c₁ d ∧
      D₂.genPoly = Polynomial.X * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ c₂ d ∧
      (∀ d ∈ S, c₁ d + c₂ d = e d) := by
  have hL : ([D₁, D₂].map Die.genPoly).prod =
      Polynomial.X ^ [D₁, D₂].length * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
    simpa using hprod
  obtain ⟨c, hc_gen, hc_sum⟩ := genPoly_list_prod_eq_cyclotomic_factorization hS hL
  refine ⟨c 0, c 1, hc_gen 0, hc_gen 1, fun d hd ↦ ?_⟩
  simpa [Fin.sum_univ_two] using hc_sum d hd

end Papers.arxiv_2408_10331
