module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Jedwab, Thomas Pender, "Two
   constructions of quaternary Legendre pairs of even length", arXiv:2408.08472,
   https://arxiv.org/abs/2408.08472, DOI: https://doi.org/10.5070/c65265417. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The First Construction of Quaternary Legendre Pairs of Even Length

Lean 4 formalization of Section 3 (`\label{sec: first construction}`), Theorem 1
(`\label{thm:main1}`), and Table 1 (`\label{table: main1}`) of Jonathan Jedwab and Thomas Pender,
*Two constructions of quaternary Legendre pairs of even length*
(`main.tex`, `arXiv:2408.08472`).

Given a finite field $\mathrm{GF}(q)$ of odd prime power order $q$ with primitive element $g$,
the Goethals–Seidel ternary sequences $k \mapsto \chi(g^{2k} - 1)$ (for $0 < k < (q - 1)/2$) and
$k \mapsto \chi(g^{2k + 1} - 1)$ (for $0 \le k < (q - 1)/2$) have a single zero entry at $k = 0$
of the first sequence. Replacing that zero entry by $1$ when $q \equiv 3 \pmod 4$ recovers
Szekeres's binary Legendre pair of odd length $(q - 1)/2$, while replacing it by $i$ when
$q \equiv 1 \pmod 4$ yields a quaternary Legendre pair of even length $(q - 1)/2$ whose first
sequence has a unique imaginary entry.

## Main declarations

- `Papers.«arxiv-2408.08472».firstConstSeqA`,
  `Papers.«arxiv-2408.08472».firstConstSeqB`,
  `Papers.«arxiv-2408.08472».firstConstSeqA_def`,
  `Papers.«arxiv-2408.08472».firstConstSeqB_def`,
  `Papers.«arxiv-2408.08472».firstConstSeqA_apply`,
  `Papers.«arxiv-2408.08472».firstConstSeqB_apply`: explicit sequences of length
  $(q - 1)/2$ built from the quadratic character of $\mathrm{GF}(q)$ and a primitive element $g$.
- `Papers.«arxiv-2408.08472».isBinarySeq_firstConstSeqB`,
  `Papers.«arxiv-2408.08472».isBinarySeq_firstConstSeqA_of_mod_four_eq_three`,
  `Papers.«arxiv-2408.08472».isQuaternarySeq_firstConstSeqA_of_mod_four_eq_one`,
  `Papers.«arxiv-2408.08472».firstConstSeqA_reflect`,
  `Papers.«arxiv-2408.08472».isLegendrePair_firstConstSeq`: alphabet, reflection
  symmetry, and Legendre pair autocorrelation properties of the first construction.
- `Papers.«arxiv-2408.08472».thm_main1_part1`,
  `Papers.«arxiv-2408.08472».thm_main1_part2`,
  `Papers.«arxiv-2408.08472».thm_main1`: existence of binary and quaternary Legendre
  pairs of length $(q - 1)/2$ for every odd prime power $q$.
- `Papers.«arxiv-2408.08472».tableMain1SeqA2`,
  `Papers.«arxiv-2408.08472».tableMain1SeqB2`, ...,
  `Papers.«arxiv-2408.08472».tableMain1SeqA40`,
  `Papers.«arxiv-2408.08472».tableMain1SeqB40`,
  `Papers.«arxiv-2408.08472».table_main1_isLegendrePair`: all $13$ even-length
  quaternary Legendre pairs of length $N \le 40$ from Table 1, verified via `GaussianInt`.

## Source correspondence

`main.tex`:
- Theorem 1 (`\label{thm:main1}`, `lines 183–189`):
  `Papers.«arxiv-2408.08472».thm_main1_part1`,
  `Papers.«arxiv-2408.08472».thm_main1_part2`,
  `Papers.«arxiv-2408.08472».thm_main1`.
- Section 3 (`\label{sec: first construction}`, `lines 411–484`):
  `Papers.«arxiv-2408.08472».firstConstSeqA`,
  `Papers.«arxiv-2408.08472».firstConstSeqB`,
  `Papers.«arxiv-2408.08472».isBinarySeq_firstConstSeqB`,
  `Papers.«arxiv-2408.08472».isBinarySeq_firstConstSeqA_of_mod_four_eq_three`,
  `Papers.«arxiv-2408.08472».isQuaternarySeq_firstConstSeqA_of_mod_four_eq_one`,
  `Papers.«arxiv-2408.08472».firstConstSeqA_reflect`,
  `Papers.«arxiv-2408.08472».isLegendrePair_firstConstSeq`.
- Table 1 (`\label{table: main1}`, `lines 486–534`):
  `Papers.«arxiv-2408.08472».table_main1_isLegendrePair`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

/-! ### 1. Explicit First Construction -/

section FirstConstructionDefs

/-- First sequence $a = (a_k)$ of length $(q - 1)/2$ in the Jedwab–Pender first construction
over a finite field $F$ of cardinality $q$ with primitive element $g$:
$a_0 = 1$ if $q \equiv 3 \pmod 4$, $a_0 = i$ if $q \equiv 1 \pmod 4$, and
$a_k = \chi(g^{2k} - 1)$ for $0 < k < (q - 1)/2$. -/
def firstConstSeqA (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ) :
    Fin ((Fintype.card F - 1) / 2) → ℂ :=
  fun k ↦
    if k.val = 0 then (if Fintype.card F % 4 = 3 then 1 else Complex.I)
    else (quadraticChar F ((g : F) ^ (2 * k.val) - 1) : ℂ)

theorem firstConstSeqA_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ) :
    firstConstSeqA F g = fun k ↦
      if k.val = 0 then (if Fintype.card F % 4 = 3 then 1 else Complex.I)
      else (quadraticChar F ((g : F) ^ (2 * k.val) - 1) : ℂ) := rfl

@[simp]
theorem firstConstSeqA_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ)
    (k : Fin ((Fintype.card F - 1) / 2)) :
    firstConstSeqA F g k =
      if k.val = 0 then (if Fintype.card F % 4 = 3 then 1 else Complex.I)
      else (quadraticChar F ((g : F) ^ (2 * k.val) - 1) : ℂ) := rfl

/-- Second sequence $b = (b_k)$ of length $(q - 1)/2$ in the Jedwab–Pender first construction
over a finite field $F$ of cardinality $q$ with primitive element $g$:
$b_k = \chi(g^{2k + 1} - 1)$ for $0 \le k < (q - 1)/2$. -/
def firstConstSeqB (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ) :
    Fin ((Fintype.card F - 1) / 2) → ℂ :=
  fun k ↦ (quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) : ℂ)

theorem firstConstSeqB_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ) :
    firstConstSeqB F g = fun k ↦ (quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) : ℂ) := rfl

@[simp]
theorem firstConstSeqB_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (g : Fˣ)
    (k : Fin ((Fintype.card F - 1) / 2)) :
    firstConstSeqB F g k = (quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) : ℂ) := rfl

end FirstConstructionDefs

/-! ### 2. Alphabet, Reflection Symmetry, and Autocorrelation Properties -/

section FirstConstructionProperties

private lemma odd_card_mod_four {q : ℕ} (hq : Odd q) : q % 4 = 3 ∨ q % 4 = 1 := by
  rcases hq with ⟨k, rfl⟩
  omega

private lemma ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
  rcases hq with ⟨k, hk⟩
  omega

private lemma orderOf_primitive_units {F : Type*} [Field F] [Fintype F] (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) : orderOf g = Fintype.card F - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]

private lemma primitive_pow_sub_one_ne_zero {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) {m : ℕ} (hm0 : 0 < m)
    (hm : m < Fintype.card F - 1) : (g : F) ^ m - 1 ≠ 0 := by
  intro hsub
  have hpow1 : (g : F) ^ m = 1 := sub_eq_zero.mp hsub
  have hgpow : g ^ m = 1 := Units.ext (by simpa using hpow1)
  have hdvd : Fintype.card F - 1 ∣ m :=
    orderOf_primitive_units g hg ▸ orderOf_dvd_iff_pow_eq_one.mpr hgpow
  exact Nat.not_lt.mpr (Nat.le_of_dvd hm0 hdvd) hm

private lemma quadraticChar_cast_isBinary {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) :
    (quadraticChar F x : ℂ) = 1 ∨ (quadraticChar F x : ℂ) = -1 := by
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- For a primitive element $g$ of a finite field $F$ of odd order $q$, the sequence
`firstConstSeqB F g` is binary. -/
theorem isBinarySeq_firstConstSeqB {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Odd (Fintype.card F)) {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsBinarySeq (firstConstSeqB F g) := by
  rw [Combinatorics.isBinarySeq_iff]
  intro k
  rw [firstConstSeqB_apply]
  rcases hq with ⟨n, hn⟩
  have hm0 : 0 < 2 * k.val + 1 := by omega
  have hm : 2 * k.val + 1 < Fintype.card F - 1 := by have := k.isLt; omega
  exact quadraticChar_cast_isBinary (primitive_pow_sub_one_ne_zero hg hm0 hm)

/-- When $q \equiv 3 \pmod 4$, the sequence `firstConstSeqA F g` is binary. -/
theorem isBinarySeq_firstConstSeqA_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq3 : Fintype.card F % 4 = 3) {g : Fˣ}
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsBinarySeq (firstConstSeqA F g) := by
  rw [Combinatorics.isBinarySeq_iff]
  intro k
  rw [firstConstSeqA_apply]
  split_ifs with hk0
  · exact Or.inl rfl
  · have hm0 : 0 < 2 * k.val := by omega
    have hm : 2 * k.val < Fintype.card F - 1 := by have := k.isLt; omega
    exact quadraticChar_cast_isBinary (primitive_pow_sub_one_ne_zero hg hm0 hm)

/-- When $q \equiv 1 \pmod 4$, the sequence `firstConstSeqA F g` is quaternary and has a unique
entry with nonzero imaginary part (at index $0$). -/
theorem isQuaternarySeq_firstConstSeqA_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq1 : Fintype.card F % 4 = 1) {g : Fˣ}
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsQuaternarySeq (firstConstSeqA F g) ∧
      ∃! k : Fin ((Fintype.card F - 1) / 2), (firstConstSeqA F g k).im ≠ 0 := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hNpos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hmod3 : Fintype.card F % 4 ≠ 3 := by omega
  have hentry : ∀ k : Fin ((Fintype.card F - 1) / 2),
      k.val ≠ 0 → firstConstSeqA F g k = 1 ∨ firstConstSeqA F g k = -1 := by
    intro k hk0
    rw [firstConstSeqA_apply]
    simp only [hk0, ↓reduceIte]
    have hm0 : 0 < 2 * k.val := by omega
    have hm : 2 * k.val < Fintype.card F - 1 := by have := k.isLt; omega
    exact quadraticChar_cast_isBinary (primitive_pow_sub_one_ne_zero hg hm0 hm)
  refine ⟨?_, ⟨0, hNpos⟩, ?_, ?_⟩
  · rw [Combinatorics.isQuaternarySeq_iff]
    intro k
    by_cases hk0 : k.val = 0
    · rw [firstConstSeqA_apply]
      simp only [hk0, hmod3, ↓reduceIte, or_true, true_or]
    · exact (hentry k hk0).imp_right fun h ↦ Or.inr (Or.inl h)
  · simp [firstConstSeqA_apply, hmod3]
  · intro k hk
    by_contra hne
    have hk0 : k.val ≠ 0 := fun hval ↦ hne (Fin.ext hval)
    rcases hentry k hk0 with h1 | hm1
    · rw [h1] at hk; simp at hk
    · rw [hm1] at hk; simp at hk

/-- Reflection relation for nonzero indices $0 < u < (q - 1)/2$ of `firstConstSeqA F g`:
$a_{(q - 1)/2 - u} = (-1)^{(q - 1)/2} a_u$. -/
theorem firstConstSeqA_reflect {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Odd (Fintype.card F)) (g : Fˣ) (u : Fin ((Fintype.card F - 1) / 2))
    (hu0 : 0 < u.val) :
    firstConstSeqA F g
        ⟨(Fintype.card F - 1) / 2 - u.val,
          Nat.sub_lt (Nat.zero_lt_of_lt u.isLt) hu0⟩ =
      (-1 : ℂ) ^ ((Fintype.card F - 1) / 2) * firstConstSeqA F g u := by
  let N := (Fintype.card F - 1) / 2
  have h2N : 2 * N = Fintype.card F - 1 := by rcases hq with ⟨n, hn⟩; omega
  have hrefl_ne : N - u.val ≠ 0 := by have := u.isLt; omega
  have hu_ne : u.val ≠ 0 := Nat.ne_of_gt hu0
  rw [firstConstSeqA_apply, firstConstSeqA_apply]
  change (if N - u.val = 0 then (if Fintype.card F % 4 = 3 then 1 else Complex.I)
    else (quadraticChar F ((g : F) ^ (2 * (N - u.val)) - 1) : ℂ)) =
    (-1 : ℂ) ^ N * (if u.val = 0 then (if Fintype.card F % 4 = 3 then 1 else Complex.I)
      else (quadraticChar F ((g : F) ^ (2 * u.val) - 1) : ℂ))
  simp only [hrefl_ne, hu_ne, ↓reduceIte]
  have hpow2N : (g : F) ^ (2 * N) = 1 := by
    rw [h2N]
    exact FiniteField.pow_card_sub_one_eq_one (g : F) (Units.ne_zero g)
  have hexp : 2 * (N - u.val) + 2 * u.val = 2 * N := by have := u.isLt; omega
  have halg : ((g : F) ^ (2 * (N - u.val)) - 1) * ((g : F) ^ u.val) ^ 2 =
      (-1 : F) * ((g : F) ^ (2 * u.val) - 1) := by
    calc
      ((g : F) ^ (2 * (N - u.val)) - 1) * ((g : F) ^ u.val) ^ 2
          = (g : F) ^ (2 * (N - u.val) + 2 * u.val) - (g : F) ^ (2 * u.val) := by
            rw [← pow_mul, mul_comm u.val 2, sub_mul, ← pow_add, one_mul]
      _ = 1 - (g : F) ^ (2 * u.val) := by rw [hexp, hpow2N]
      _ = (-1 : F) * ((g : F) ^ (2 * u.val) - 1) := by ring
  have hchi := congrArg (quadraticChar F) halg
  have hmod2 : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hq
  rw [map_mul, map_mul, quadraticChar_sq_one' (pow_ne_zero _ (Units.ne_zero g)), mul_one,
    quadraticChar_neg_one (ringChar_ne_two_of_odd_card hq), ZMod.χ₄_eq_neg_one_pow hmod2] at hchi
  have hdiv : Fintype.card F / 2 = N := by rcases hq with ⟨n, hn⟩; omega
  rw [hdiv] at hchi
  exact_mod_cast hchi

private lemma firstConstSeqA_zero_mul_add_reflect {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Odd (Fintype.card F)) (g : Fˣ)
    (u : Fin ((Fintype.card F - 1) / 2)) (hu0 : 0 < u.val) :
    firstConstSeqA F g ⟨0, Nat.zero_lt_of_lt u.isLt⟩ * firstConstSeqA F g u +
      firstConstSeqA F g
          ⟨(Fintype.card F - 1) / 2 - u.val, Nat.sub_lt (Nat.zero_lt_of_lt u.isLt) hu0⟩ *
        star (firstConstSeqA F g ⟨0, Nat.zero_lt_of_lt u.isLt⟩) = 0 := by
  rw [firstConstSeqA_reflect hq g u hu0,
    firstConstSeqA_apply F g ⟨0, Nat.zero_lt_of_lt u.isLt⟩]
  simp only [↓reduceIte]
  rcases hq with ⟨k, hk⟩
  rcases odd_card_mod_four ⟨k, hk⟩ with hq3 | hq1
  · have hodd : Odd ((Fintype.card F - 1) / 2) := ⟨(Fintype.card F - 1) / 4, by omega⟩
    simp only [hq3, ↓reduceIte, hodd.neg_one_pow, one_mul, star_one]
    ring
  · have heven : Even ((Fintype.card F - 1) / 2) := ⟨(Fintype.card F - 1) / 4, by omega⟩
    have hne3 : Fintype.card F % 4 ≠ 3 := by omega
    simp only [hne3, ↓reduceIte, heven.neg_one_pow, one_mul, Complex.star_def, Complex.conj_I]
    ring

private lemma quadraticChar_sum_shifted_eq_neg_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Odd (Fintype.card F)) {g : Fˣ}
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) (u : Fin ((Fintype.card F - 1) / 2))
    (hu0 : u.val ≠ 0) :
    ∑ m : Fin (2 * ((Fintype.card F - 1) / 2)),
      quadraticChar F ((g : F) ^ m.val - 1) *
        quadraticChar F ((g : F) ^ (m.val + 2 * u.val) - 1) = -2 := by
  let N := (Fintype.card F - 1) / 2
  have h2N : 2 * N = Fintype.card F - 1 := by rcases hq with ⟨n, hn⟩; omega
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hq
  have hord : orderOf g = 2 * N := h2N ▸ orderOf_primitive_units g hg
  have hinj : Function.Injective (fun m : Fin (2 * N) ↦ g ^ m.val) := by
    intro m₁ m₂ hm
    have hdiff : ∀ a b : Fin (2 * N), a.val ≤ b.val → g ^ a.val = g ^ b.val → a = b := by
      intro a b hab heq
      have hpow1 : g ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel (a := g ^ a.val)
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq]
      have hdvd : 2 * N ∣ b.val - a.val := by
        have h := orderOf_dvd_iff_pow_eq_one.mpr hpow1
        rwa [hord] at h
      have hsub0 : b.val - a.val = 0 := by
        by_contra hne
        exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (by omega)
      exact Fin.ext (by omega)
    rcases le_total m₁.val m₂.val with h | h
    · exact hdiff m₁ m₂ h hm
    · exact (hdiff m₂ m₁ h hm.symm).symm
  have hbij : Function.Bijective (fun m : Fin (2 * N) ↦ g ^ m.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, h2N]⟩
  let c : F := (g : F) ^ (2 * u.val)
  have hc0 : c ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  have hc1 : c ≠ 1 := sub_ne_zero.mp
    (primitive_pow_sub_one_ne_zero hg (by omega) (by have := u.isLt; omega))
  have hchic : quadraticChar F c = 1 := by
    have hcsq : c = ((g : F) ^ u.val) ^ 2 := by rw [← pow_mul, mul_comm u.val 2]
    rw [hcsq]
    exact quadraticChar_sq_one' (pow_ne_zero _ (Units.ne_zero g))
  have hsum_units :
      ∑ m : Fin (2 * N),
        quadraticChar F ((g : F) ^ m.val - 1) *
          quadraticChar F ((g : F) ^ (m.val + 2 * u.val) - 1) =
      ∑ x : Fˣ, quadraticChar F ((x : F) - 1) * quadraticChar F ((x : F) * c - 1) := by
    refine Fintype.sum_bijective (fun m : Fin (2 * N) ↦ g ^ m.val) hbij _ _ fun m ↦ ?_
    simp [c, pow_add]
  have hsum_field :
      ∑ x : F, quadraticChar F (x - 1) * quadraticChar F (x * c - 1) =
        1 + ∑ x : Fˣ, quadraticChar F ((x : F) - 1) * quadraticChar F ((x : F) * c - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    congr 1
    · rw [zero_sub, zero_mul, zero_sub, ← map_mul, ← sq,
        quadraticChar_sq_one' (neg_ne_zero.mpr one_ne_zero)]
    · refine (Finset.sum_nbij (fun x : Fˣ ↦ (x : F))
        (fun x _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun y hy ↦ ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
  let d : F := 1 - c⁻¹
  have hd0 : d ≠ 0 := by
    intro hd
    have hinv1 : c⁻¹ = 1 := (sub_eq_zero.mp hd).symm
    exact hc1 (inv_eq_one.mp hinv1)
  have hjacobi : ∑ x : F, quadraticChar F (x - 1) * quadraticChar F (x * c - 1) = -1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : F))]
    simp only [Equiv.coe_addRight]
    have hcongr : ∀ h : F,
        quadraticChar F (h + 1 - 1) * quadraticChar F ((h + 1) * c - 1) =
          quadraticChar F h * quadraticChar F (h + d) := by
      intro h
      have harg : (h + 1) * c - 1 = c * (h + d) := by
        simp only [d]
        calc
          (h + 1) * c - 1 = c * h + c - 1 := by ring
          _ = c * h + c - c * c⁻¹ := by rw [mul_inv_cancel₀ hc0]
          _ = c * (h + (1 - c⁻¹)) := by ring
      rw [add_sub_cancel_right, harg, map_mul, hchic, one_mul]
    simp_rw [hcongr]
    have hJ := TauCeti.sum_quadraticChar_mul_sub hF (-d)
    rw [ite_eq_right (neg_ne_zero.mpr hd0)] at hJ
    have hneg1_sq : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
      rw [← map_mul, ← sq]
      exact quadraticChar_sq_one' (neg_ne_zero.mpr one_ne_zero)
    have hJ' : ∑ h : F, quadraticChar F (-1) * quadraticChar F (h * (-d - h)) = -1 := by
      rw [← Finset.mul_sum, hJ, ← mul_assoc, hneg1_sq, one_mul]
    have hterm (h : F) : quadraticChar F (-1) * quadraticChar F (h * (-d - h)) =
        quadraticChar F h * quadraticChar F (h + d) := by
      have hneg_alg : h * (-d - h) = (-1 : F) * (h * (h + d)) := by ring
      rw [hneg_alg, map_mul (quadraticChar F) (-1) (h * (h + d)), ← mul_assoc, hneg1_sq,
        one_mul, map_mul]
    simp_rw [← hterm]
    exact hJ'
  rw [hsum_units]
  linarith

private lemma firstConstSeq_autocorr_sum_eq_neg_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Odd (Fintype.card F)) {g : Fˣ}
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) (u : Fin ((Fintype.card F - 1) / 2))
    (hu0 : u.val ≠ 0) :
    Combinatorics.periodicAutocorr (firstConstSeqA F g) u +
      Combinatorics.periodicAutocorr (firstConstSeqB F g) u = -2 := by
  let N := (Fintype.card F - 1) / 2
  have h2N : 2 * N = Fintype.card F - 1 := by rcases hq with ⟨n, hn⟩; omega
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
  have hN_pos : 0 < N := Nat.zero_lt_of_lt u.isLt
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hpow_mod : ∀ k : Fin N, (g : F) ^ (2 * (k + u).val) = (g : F) ^ (2 * k.val + 2 * u.val) := by
    intro k
    have hval : (k + u).val = (k.val + u.val) % N := Fin.val_add k u
    have hmod : N * ((k.val + u.val) / N) + (k.val + u.val) % N = k.val + u.val :=
      Nat.div_add_mod (k.val + u.val) N
    have hdiv : 2 * (k.val + u.val) = (2 * N) * ((k.val + u.val) / N) + 2 * (k + u).val := by
      calc
        2 * (k.val + u.val) = 2 * (N * ((k.val + u.val) / N) + (k.val + u.val) % N) := by
          rw [hmod]
        _ = (2 * N) * ((k.val + u.val) / N) + 2 * (k + u).val := by
          rw [hval]
          ring
    calc
      (g : F) ^ (2 * (k + u).val)
          = 1 ^ ((k.val + u.val) / N) * (g : F) ^ (2 * (k + u).val) := by rw [one_pow, one_mul]
      _ = ((g : F) ^ (2 * N)) ^ ((k.val + u.val) / N) * (g : F) ^ (2 * (k + u).val) := by
          rw [h2N, FiniteField.pow_card_sub_one_eq_one (g : F) (Units.ne_zero g)]
      _ = (g : F) ^ (2 * k.val + 2 * u.val) := by
          rw [← pow_mul, ← pow_add, ← hdiv, Nat.mul_add]
  let k0 : Fin N := ⟨0, hN_pos⟩
  let k1 : Fin N := ⟨N - u.val, Nat.sub_lt hN_pos hu_pos⟩
  have hk01 : k0 ≠ k1 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [k0, k1] at hv
    have := u.isLt
    omega
  have hk0_add : k0 + u = u := zero_add u
  have hk1_add : k1 + u = k0 := by
    ext
    rw [Fin.val_add]
    simp only [k1, k0]
    have hsub_add : N - u.val + u.val = N := Nat.sub_add_cancel (Nat.le_of_lt u.isLt)
    rw [hsub_add, Nat.mod_self]
  have hadd_ne_zero : ∀ k : Fin N, k ≠ k1 → (k + u).val ≠ 0 := by
    intro k hk hval0
    apply hk
    ext
    rw [Fin.val_add] at hval0
    have hlt2N : k.val + u.val < 2 * N := by have := k.isLt; have := u.isLt; omega
    have hpos : 0 < k.val + u.val := by omega
    have heqN : k.val + u.val = N := by
      have hdvd : N ∣ k.val + u.val := Nat.dvd_of_mod_eq_zero hval0
      rcases hdvd with ⟨q', hq'⟩
      have hq'1 : q' = 1 := by nlinarith
      subst hq'1
      simpa using hq'
    simp only [k1]
    omega
  have hRa_split : Combinatorics.periodicAutocorr (firstConstSeqA F g) u =
      ∑ k : Fin N, ((quadraticChar F ((g : F) ^ (2 * k.val) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 2 * u.val) - 1) : ℤ) : ℂ) := by
    rw [Combinatorics.periodicAutocorr_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    have hk1_mem : k1 ∈ Finset.univ.erase k0 :=
      Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase k0) _ hk1_mem]
    have hcancel : firstConstSeqA F g k0 * star (firstConstSeqA F g (k0 + u)) +
        firstConstSeqA F g k1 * star (firstConstSeqA F g (k1 + u)) = 0 := by
      rw [hk0_add, hk1_add]
      have hu_real : star (firstConstSeqA F g u) = firstConstSeqA F g u := by
        rw [firstConstSeqA_apply F g u]
        simp [hu0]
      rw [hu_real]
      exact firstConstSeqA_zero_mul_add_reflect hq g u hu_pos
    have hhead :
        firstConstSeqA F g k0 * star (firstConstSeqA F g (k0 + u)) +
          (firstConstSeqA F g k1 * star (firstConstSeqA F g (k1 + u)) +
            ∑ k ∈ (Finset.univ.erase k0).erase k1,
              firstConstSeqA F g k * star (firstConstSeqA F g (k + u))) =
          ∑ k ∈ (Finset.univ.erase k0).erase k1,
            firstConstSeqA F g k * star (firstConstSeqA F g (k + u)) := by
      linear_combination hcancel
    rw [hhead]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    rw [← Finset.add_sum_erase (Finset.univ.erase k0) _ hk1_mem]
    have hzero0 : ((quadraticChar F ((g : F) ^ (2 * k0.val) - 1) *
        quadraticChar F ((g : F) ^ (2 * k0.val + 2 * u.val) - 1) : ℤ) : ℂ) = 0 := by
      simp [k0]
    have hzero1 : ((quadraticChar F ((g : F) ^ (2 * k1.val) - 1) *
        quadraticChar F ((g : F) ^ (2 * k1.val + 2 * u.val) - 1) : ℤ) : ℂ) = 0 := by
      have hexp1 : 2 * k1.val + 2 * u.val = 2 * N := by
        simp only [k1]; have := u.isLt; omega
      have hpow1 : (g : F) ^ (2 * k1.val + 2 * u.val) = 1 := by
        rw [hexp1, h2N]
        exact FiniteField.pow_card_sub_one_eq_one (g : F) (Units.ne_zero g)
      simp [hpow1]
    rw [hzero0, hzero1, zero_add, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
    have hk_ne0 : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_val0 : k.val ≠ 0 := fun hv ↦ hk_ne0 (Fin.ext hv)
    have hku_val0 : (k + u).val ≠ 0 := hadd_ne_zero k hk_ne1
    rw [firstConstSeqA_apply F g k, firstConstSeqA_apply F g (k + u)]
    simp [hk_val0, hku_val0, hpow_mod k]
  have hRb_split : Combinatorics.periodicAutocorr (firstConstSeqB F g) u =
      ∑ k : Fin N, ((quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 1 + 2 * u.val) - 1) : ℤ) : ℂ) := by
    rw [Combinatorics.periodicAutocorr_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [firstConstSeqB_apply, firstConstSeqB_apply]
    have hexp_odd : (g : F) ^ (2 * (k + u).val + 1) = (g : F) ^ (2 * k.val + 1 + 2 * u.val) := by
      rw [pow_succ, hpow_mod k, ← pow_succ,
        show 2 * k.val + 2 * u.val + 1 = 2 * k.val + 1 + 2 * u.val by ring]
    rw [hexp_odd]
    simp
  let e_parity : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
    { toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
      invFun := fun m ↦ if m.val % 2 = 0 then Sum.inl ⟨m.val / 2, by omega⟩
        else Sum.inr ⟨m.val / 2, by omega⟩
      left_inv := fun s ↦ by
        rcases s with k | k
        · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceIte, Sum.inl.injEq]
          exact Fin.ext (by simp)
        · have hm1 : (2 * k.val + 1) % 2 = 1 := by omega
          simp only [Sum.elim_inr, hm1, one_ne_zero, ↓reduceIte, Sum.inr.injEq]
          exact Fin.ext (by simp; omega)
      right_inv := fun m ↦ by
        ext
        by_cases hm : m.val % 2 = 0 <;> simp [hm] <;> omega }
  have hsum_pair :
      ∑ s : Fin N ⊕ Fin N,
        quadraticChar F ((g : F) ^ (e_parity s).val - 1) *
          quadraticChar F ((g : F) ^ ((e_parity s).val + 2 * u.val) - 1) =
      (∑ k : Fin N, quadraticChar F ((g : F) ^ (2 * k.val) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 2 * u.val) - 1)) +
      (∑ k : Fin N, quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 1 + 2 * u.val) - 1)) :=
    Fintype.sum_sum_type _
  have hcombine :
      (∑ k : Fin N, quadraticChar F ((g : F) ^ (2 * k.val) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 2 * u.val) - 1)) +
      (∑ k : Fin N, quadraticChar F ((g : F) ^ (2 * k.val + 1) - 1) *
        quadraticChar F ((g : F) ^ (2 * k.val + 1 + 2 * u.val) - 1)) =
      ∑ m : Fin (2 * N), quadraticChar F ((g : F) ^ m.val - 1) *
        quadraticChar F ((g : F) ^ (m.val + 2 * u.val) - 1) := by
    rw [← hsum_pair]
    exact Fintype.sum_equiv e_parity _ _ fun _ ↦ rfl
  rw [hRa_split, hRb_split, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_add, hcombine,
    quadraticChar_sum_shifted_eq_neg_two hq hg u hu0]
  norm_num

/-- **First construction of binary and quaternary Legendre pairs**: for any finite field $F$ of
odd order $q$ and any primitive element $g \in F^\times$, `(firstConstSeqA F g, firstConstSeqB F g)`
is a Legendre pair of length $(q - 1)/2$. -/
theorem isLegendrePair_firstConstSeq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Odd (Fintype.card F)) {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    Combinatorics.IsLegendrePair (firstConstSeqA F g) (firstConstSeqB F g) := by
  rw [Combinatorics.isLegendrePair_iff]
  refine ⟨?_, (isBinarySeq_firstConstSeqB hq hg).isQuaternarySeq,
    firstConstSeq_autocorr_sum_eq_neg_two hq hg⟩
  rcases odd_card_mod_four hq with hq3 | hq1
  · exact (isBinarySeq_firstConstSeqA_of_mod_four_eq_three hq3 hg).isQuaternarySeq
  · exact (isQuaternarySeq_firstConstSeqA_of_mod_four_eq_one hq1 hg).1

end FirstConstructionProperties

/-! ### 3. Theorem 1 (`thm:main1`) -/

section MainTheoremOne

/-- **Theorem 1 (i)** (`\label{thm:main1}`): if $q \equiv 3 \pmod 4$ is a prime power, then there
exists a binary Legendre pair of length $(q - 1)/2$. -/
theorem thm_main1_part1 {q : ℕ} (hq : IsPrimePow q) (hq3 : q % 4 = 3) :
    ∃ a b : Fin ((q - 1) / 2) → ℂ,
      Combinatorics.IsBinarySeq a ∧ Combinatorics.IsBinarySeq b ∧
        Combinatorics.IsLegendrePair a b := by
  rcases hq with ⟨p, k, hp, hk, hpk⟩
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  rw [← hcard] at hq3 ⊢
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨firstConstSeqA F g, firstConstSeqB F g,
    isBinarySeq_firstConstSeqA_of_mod_four_eq_three hq3 hg,
    isBinarySeq_firstConstSeqB hodd hg,
    isLegendrePair_firstConstSeq hodd hg⟩

/-- **Theorem 1 (ii)** (`\label{thm:main1}`): if $q \equiv 1 \pmod 4$ is a prime power, then there
exists a quaternary Legendre pair $(a, b)$ of length $(q - 1)/2$ for which $a$ has only one
imaginary element and $b$ is binary. -/
theorem thm_main1_part2 {q : ℕ} (hq : IsPrimePow q) (hq1 : q % 4 = 1) :
    ∃ a b : Fin ((q - 1) / 2) → ℂ,
      Combinatorics.IsLegendrePair a b ∧
        (∃! k : Fin ((q - 1) / 2), (a k).im ≠ 0) ∧
        Combinatorics.IsBinarySeq b := by
  rcases hq with ⟨p, k, hp, hk, hpk⟩
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  rw [← hcard] at hq1 ⊢
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨firstConstSeqA F g, firstConstSeqB F g,
    isLegendrePair_firstConstSeq hodd hg,
    (isQuaternarySeq_firstConstSeqA_of_mod_four_eq_one hq1 hg).2,
    isBinarySeq_firstConstSeqB hodd hg⟩

/-- **Theorem 1** (`\label{thm:main1}`): for every odd prime power $q$, if $q \equiv 3 \pmod 4$
there exists a binary Legendre pair of length $(q - 1)/2$, and if $q \equiv 1 \pmod 4$ there exists
a quaternary Legendre pair $(a, b)$ of length $(q - 1)/2$ for which $a$ has a single imaginary entry
and $b$ is binary. -/
theorem thm_main1 {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q) :
    (q % 4 = 3 →
      ∃ a b : Fin ((q - 1) / 2) → ℂ,
        Combinatorics.IsBinarySeq a ∧ Combinatorics.IsBinarySeq b ∧
          Combinatorics.IsLegendrePair a b) ∧
    (q % 4 = 1 →
      ∃ a b : Fin ((q - 1) / 2) → ℂ,
        Combinatorics.IsLegendrePair a b ∧
          (∃! k : Fin ((q - 1) / 2), (a k).im ≠ 0) ∧
          Combinatorics.IsBinarySeq b) := by
  have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
    obtain ⟨m, rfl⟩ := hq_odd
    omega
  rcases hmod with hq1 | hq3
  · exact ⟨fun h3 ↦ by omega, fun _ ↦ thm_main1_part2 hq hq1⟩
  · exact ⟨fun _ ↦ thm_main1_part1 hq hq3, fun h1 ↦ by omega⟩

end MainTheoremOne

/-! ### 4. Table 1: Even-Length Quaternary Legendre Pairs of Length `N ≤ 40` (`table: main1`) -/

section TableOne

private def listAutocorrAux : List GaussianInt → List GaussianInt → GaussianInt → GaussianInt
  | x :: xs, y :: ys, acc => listAutocorrAux xs ys (acc + x * star y)
  | _, _, acc => acc

private def listAutocorr (xs : List GaussianInt) (u : ℕ) : GaussianInt :=
  listAutocorrAux xs (xs.drop u ++ xs.take u) 0

private lemma listAutocorrAux_eq_sum :
    ∀ (xs ys : List GaussianInt) (hlen : xs.length = ys.length) (acc : GaussianInt),
      listAutocorrAux xs ys acc =
        acc + ∑ i : Fin xs.length, xs[i.val]'i.isLt * star (ys[i.val]'(hlen ▸ i.isLt))
  | [], [], _, acc => by simp [listAutocorrAux]
  | x :: xs, y :: ys, hlen, acc => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    rw [listAutocorrAux, listAutocorrAux_eq_sum xs ys hlen' (acc + x * star y)]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, add_assoc]

private lemma getElem_drop_append_take (xs : List GaussianInt) (u i : ℕ)
    (hu : u < xs.length) (hi : i < xs.length)
    (hbound : i < (xs.drop u ++ xs.take u).length) :
    (xs.drop u ++ xs.take u)[i]'hbound =
      xs[(i + u) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu)) := by
  have hdrop : (xs.drop u).length = xs.length - u := List.length_drop
  by_cases hlt : i < (xs.drop u).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hidx : u + i < xs.length := by omega
    congr 1
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_take]
    congr 1
    have hge : xs.length ≤ i + u := by omega
    have hmod : (i + u) % xs.length = i + u - xs.length := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma periodicAutocorr_eq_listAutocorr {N : ℕ} (a : Fin N → GaussianInt) (u : Fin N) :
    Combinatorics.periodicAutocorr a u = listAutocorr (List.ofFn a) u.val := by
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)⟩
  have hlen :
      (List.ofFn a).length = ((List.ofFn a).drop u.val ++ (List.ofFn a).take u.val).length := by
    simp
  rw [listAutocorr, listAutocorrAux_eq_sum _ _ hlen 0, zero_add,
    Combinatorics.periodicAutocorr_eq_sum]
  refine (Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i ↦ ?_).symm
  have hxi : (List.ofFn a)[i.val]'i.isLt = a (finCongr List.length_ofFn i) :=
    List.getElem_ofFn i.isLt
  have hyi : ((List.ofFn a).drop u.val ++ (List.ofFn a).take u.val)[i.val]'(hlen ▸ i.isLt) =
      a (finCongr List.length_ofFn i + u) := by
    rw [getElem_drop_append_take (List.ofFn a) u.val i.val (by rw [List.length_ofFn]; exact u.isLt)
      i.isLt, List.getElem_ofFn]
    congr 1
    ext
    simp [Fin.val_add, List.length_ofFn]
  rw [hxi, hyi]

private lemma isLegendrePair_of_listAutocorr {N : ℕ} (a b : Fin N → GaussianInt)
    (ha : ∀ x ∈ List.ofFn a, x = 1 ∨ x = ⟨0, 1⟩ ∨ x = -1 ∨ x = ⟨0, -1⟩)
    (hb : ∀ x ∈ List.ofFn b, x = 1 ∨ x = ⟨0, 1⟩ ∨ x = -1 ∨ x = ⟨0, -1⟩)
    (hcorr : ∀ u ∈ List.range N, u ≠ 0 →
      listAutocorr (List.ofFn a) u + listAutocorr (List.ofFn b) u = -2) :
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ a) (GaussianInt.toComplex ∘ b) := by
  rw [Combinatorics.isLegendrePair_comp_gaussianIntToComplex]
  refine ⟨fun k ↦ ha (a k) (List.mem_ofFn.mpr ⟨k, rfl⟩),
    fun k ↦ hb (b k) (List.mem_ofFn.mpr ⟨k, rfl⟩), fun u hu ↦ ?_⟩
  rw [periodicAutocorr_eq_listAutocorr a u, periodicAutocorr_eq_listAutocorr b u]
  exact hcorr u.val (List.mem_range.mpr u.isLt) hu

/-- Length-$2$ quaternary sequence $a = (i, -1)$ from Table 1 ($q = 5$). -/
def tableMain1SeqA2 : Fin 2 → GaussianInt :=
  ![⟨0, 1⟩, -1]

/-- Length-$2$ binary sequence $b = (-1, 1)$ from Table 1 ($q = 5$). -/
def tableMain1SeqB2 : Fin 2 → GaussianInt :=
  ![-1, 1]

/-- Length-$4$ quaternary sequence $a = (i, -1, 1, -1)$ from Table 1 ($q = 9$). -/
def tableMain1SeqA4 : Fin 4 → GaussianInt :=
  ![⟨0, 1⟩, -1, 1, -1]

/-- Length-$4$ binary sequence $b = (1, -1, -1, 1)$ from Table 1 ($q = 9$). -/
def tableMain1SeqB4 : Fin 4 → GaussianInt :=
  ![1, -1, -1, 1]

/-- Length-$6$ quaternary sequence $a = (i, 1, -1, -1, -1, 1)$ from Table 1 ($q = 13$). -/
def tableMain1SeqA6 : Fin 6 → GaussianInt :=
  ![⟨0, 1⟩, 1, -1, -1, -1, 1]

/-- Length-$6$ binary sequence $b = (-1, 1, -1, -1, 1, 1)$ from Table 1 ($q = 13$). -/
def tableMain1SeqB6 : Fin 6 → GaussianInt :=
  ![-1, 1, -1, -1, 1, 1]

/-- Length-$8$ quaternary sequence $a = (i, 1, -1, -1, 1, -1, -1, 1)$ from Table 1 ($q = 17$). -/
def tableMain1SeqA8 : Fin 8 → GaussianInt :=
  ![⟨0, 1⟩, 1, -1, -1, 1, -1, -1, 1]

/-- Length-$8$ binary sequence $b = (-1, 1, 1, 1, -1, 1, -1, -1)$ from Table 1 ($q = 17$). -/
def tableMain1SeqB8 : Fin 8 → GaussianInt :=
  ![-1, 1, 1, 1, -1, 1, -1, -1]

/-- Length-$12$ quaternary sequence $a$ from Table 1 ($q = 25$). -/
def tableMain1SeqA12 : Fin 12 → GaussianInt :=
  ![⟨0, 1⟩, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1]

/-- Length-$12$ binary sequence $b$ from Table 1 ($q = 25$). -/
def tableMain1SeqB12 : Fin 12 → GaussianInt :=
  ![1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1]

/-- Length-$14$ quaternary sequence $a$ from Table 1 ($q = 29$). -/
def tableMain1SeqA14 : Fin 14 → GaussianInt :=
  ![⟨0, 1⟩, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1]

/-- Length-$14$ binary sequence $b$ from Table 1 ($q = 29$). -/
def tableMain1SeqB14 : Fin 14 → GaussianInt :=
  ![-1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1]

/-- Length-$18$ quaternary sequence $a$ from Table 1 ($q = 37$). -/
def tableMain1SeqA18 : Fin 18 → GaussianInt :=
  ![⟨0, 1⟩, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1]

/-- Length-$18$ binary sequence $b$ from Table 1 ($q = 37$). -/
def tableMain1SeqB18 : Fin 18 → GaussianInt :=
  ![-1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1]

/-- Length-$20$ quaternary sequence $a$ from Table 1 ($q = 41$). -/
def tableMain1SeqA20 : Fin 20 → GaussianInt :=
  ![⟨0, 1⟩, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1]

/-- Length-$20$ binary sequence $b$ from Table 1 ($q = 41$). -/
def tableMain1SeqB20 : Fin 20 → GaussianInt :=
  ![-1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1]

/-- Length-$24$ quaternary sequence $a$ from Table 1 ($q = 49$). -/
def tableMain1SeqA24 : Fin 24 → GaussianInt :=
  ![⟨0, 1⟩, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1]

/-- Length-$24$ binary sequence $b$ from Table 1 ($q = 49$). -/
def tableMain1SeqB24 : Fin 24 → GaussianInt :=
  ![1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1]

/-- Length-$26$ quaternary sequence $a$ from Table 1 ($q = 53$). -/
def tableMain1SeqA26 : Fin 26 → GaussianInt :=
  ![⟨0, 1⟩, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1]

/-- Length-$26$ binary sequence $b$ from Table 1 ($q = 53$). -/
def tableMain1SeqB26 : Fin 26 → GaussianInt :=
  ![-1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1]

/-- Length-$30$ quaternary sequence $a$ from Table 1 ($q = 61$). -/
def tableMain1SeqA30 : Fin 30 → GaussianInt :=
  ![⟨0, 1⟩, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1,
    1, -1, -1, 1, 1]

/-- Length-$30$ binary sequence $b$ from Table 1 ($q = 61$). -/
def tableMain1SeqB30 : Fin 30 → GaussianInt :=
  ![-1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1,
    -1, 1, 1]

/-- Length-$36$ quaternary sequence $a$ from Table 1 ($q = 73$). -/
def tableMain1SeqA36 : Fin 36 → GaussianInt :=
  ![⟨0, 1⟩, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1,
    -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1]

/-- Length-$36$ binary sequence $b$ from Table 1 ($q = 73$). -/
def tableMain1SeqB36 : Fin 36 → GaussianInt :=
  ![-1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1,
    -1, -1, -1, 1, 1, 1, -1, 1, 1, 1]

/-- Length-$40$ quaternary sequence $a$ from Table 1 ($q = 81$). -/
def tableMain1SeqA40 : Fin 40 → GaussianInt :=
  ![⟨0, 1⟩, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1,
    -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1]

/-- Length-$40$ binary sequence $b$ from Table 1 ($q = 81$). -/
def tableMain1SeqB40 : Fin 40 → GaussianInt :=
  ![1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1,
    -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1]

/-- **Table 1** (`\label{table: main1}`): all $13$ even-length quaternary Legendre pairs of length
$N \le 40$ ($N \in \{2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 36, 40\}$) from the first
construction. -/
theorem table_main1_isLegendrePair :
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA2)
      (GaussianInt.toComplex ∘ tableMain1SeqB2) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA4)
      (GaussianInt.toComplex ∘ tableMain1SeqB4) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA6)
      (GaussianInt.toComplex ∘ tableMain1SeqB6) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA8)
      (GaussianInt.toComplex ∘ tableMain1SeqB8) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA12)
      (GaussianInt.toComplex ∘ tableMain1SeqB12) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA14)
      (GaussianInt.toComplex ∘ tableMain1SeqB14) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA18)
      (GaussianInt.toComplex ∘ tableMain1SeqB18) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA20)
      (GaussianInt.toComplex ∘ tableMain1SeqB20) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA24)
      (GaussianInt.toComplex ∘ tableMain1SeqB24) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA26)
      (GaussianInt.toComplex ∘ tableMain1SeqB26) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA30)
      (GaussianInt.toComplex ∘ tableMain1SeqB30) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA36)
      (GaussianInt.toComplex ∘ tableMain1SeqB36) ∧
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ tableMain1SeqA40)
      (GaussianInt.toComplex ∘ tableMain1SeqB40) := by
  refine ⟨isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr _ _ (by decide) (by decide) (by decide)⟩

end TableOne

end Papers.arxiv_2408_08472
