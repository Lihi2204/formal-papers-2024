module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Capitelli, Francisco Somma, "On
   sequences arising from randomizing subtraction games", arXiv:2405.19593,
   https://arxiv.org/abs/2405.19593. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.BinetOperator
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2405_19593.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Randomized One-Pile Subtraction Games: The General Case

This module formalizes Section 3 of Capitelli and Somma, *"On sequences arising from randomizing
subtraction games"* (`arXiv:2405.19593`), treating arbitrary finite subtraction sets
`S = {k₁, ..., k_t}` with `gcd S = 1` (and arbitrary subtraction sets via the `divGcdS` reduction).

We define the complement difference set `diffSetS`, establish the coprimality equivalence
`gcdS (diffSetS S) = gcdS S`, prove the unit-disc and unit-circle root characterization for the
characteristic polynomial `charPolyS S`, deduce convergence to `1 / 2` whenever `S` (or
`divGcdS S`) contains an even element, construct the explicit quotient polynomial
`quotPolyS S = χ_S(x) / (x + 1)` and the alternating limit coefficient `alphaOneGeneral S` in the
all-odd case, prove unconditional convergence of the even and odd subsequences to
`1 / 2 ± alphaOneGeneral S` (and match with the Binet coefficient of `-1` when `charPolyS S` is
separable), and formalize the two open problems from Section 3 together with their convergence
equivalence and small benchmark instances.

## Main declarations

* `diffSetS`, `gcdS_diffSetS_eq_gcdS`, `gcdS_eq_one_iff_forall_dvd_sub`: complement differences
  `d_i = k_t - k_i` (`1 ≤ i < t`) and `d_t = k_t`, with exact GCD preservation.
* `norm_le_one_of_isRoot_charPolyS`, `norm_eq_one_of_isRoot_charPolyS_iff`,
  `norm_lt_one_of_isRoot_charPolyS_of_ne_neg_one`, `forall_root_norm_lt_one_of_exists_even`,
  `rootMultiplicity_charPolyS_neg_one_of_forall_odd`: root bounds, unit-circle characterization, and
  simplicity of `-1` for `charPolyS S`.
* `tendsto_subtractionSeq_half_of_exists_even`,
  `tendsto_subtractionSeq_half_of_exists_even_divGcdS`: convergence of `subtractionSeq S` to `1 / 2`
  whenever a coprime subtraction set (or its GCD reduction) contains an even move.
* `quotPolyS`, `quotPolyS_mul_X_add_one`, `quotPolyS_eval_neg_one`, `alphaOneGeneral`: explicit
  quotient polynomial `χ_S(x) / (x + 1)` and the alternating limit offset `α₁`.
* `tendsto_subtractionSeq_even_of_forall_odd`, `tendsto_subtractionSeq_odd_of_forall_odd`,
  `binetCoeff_neg_one_eq_alphaOneGeneral`: even/odd subsequence convergence in the all-odd coprime
  case and identification with the Binet coefficient of `-1` under separability.
* `AllOddCharPolySimpleRoots`, `AllOddAlphaOneNonzero`, `alphaOneGeneral_ne_zero_iff_not_tendsto`,
  `tendsto_subtractionSeq_iff_exists_even_of_allOddAlphaOneNonzero`: the two open problems of
  Section 3, equivalence with non-convergence, and concrete verified examples.

## Source correspondence

* Section 3, complement differences (l. 327): `diffSetS`, `gcdS_diffSetS_eq_gcdS`,
  `gcdS_eq_one_iff_forall_dvd_sub`.
* `Prop:RootsGeneral`: `norm_le_one_of_isRoot_charPolyS`, `norm_eq_one_of_isRoot_charPolyS_iff`,
  `forall_root_norm_lt_one_of_exists_even`, `rootMultiplicity_charPolyS_neg_one_of_forall_odd`.
* `Thm:MainGeneral`: `tendsto_subtractionSeq_half_of_exists_even`,
  `tendsto_subtractionWinProb_half_of_exists_even`,
  `tendsto_subtractionSeq_half_of_exists_even_divGcdS`.
* `Conj:roots`: `AllOddCharPolySimpleRoots`, `AllOddCharPolySimpleRoots.separable_of_forall_odd`.
* Section 3, quotient polynomial and `α₁` (ll. 354--364): `quotPolyS`, `quotPolyS_mul_X_add_one`,
  `quotPolyS_eval_neg_one`, `derivative_charPolyS_eval_neg_one`, `alphaOneGeneral`,
  `tendsto_subtractionSeq_even_of_forall_odd`, `tendsto_subtractionSeq_odd_of_forall_odd`,
  `binetCoeff_neg_one_eq_alphaOneGeneral`.
  Note: the source prose (ll. 354--363) writes the inner summation range as
  `d_{t-j+1} ≤ i ≤ d_{t-j} - 1` (`j = 1, ..., t`), reversing the order of `d_1 > ... > d_{t-1}`
  and referencing undefined `d_0` in place of `d_t = k_t` (while writing `d_t = k_t` in place of
  `0`); `quotPolyS` and `alphaOneGeneral` use the exact mathematical coefficient count
  `(S.filter (fun k ↦ k_t - k ≤ i)).card` over `0 ≤ i < k_t`, matching the ascending partition
  `0 < d_{t-1} < ... < d_1 < d_t = k_t`.
* `Question`: `AllOddAlphaOneNonzero`, `alphaOneGeneral_ne_zero_iff_not_tendsto`,
  `tendsto_subtractionSeq_iff_exists_even_of_allOddAlphaOneNonzero`.
-/

public section

open Filter Finset Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2405_19593

/-! ### 1. Complement differences and coprimality -/

/-- The set of complement differences `{k_t - k | k ∈ S, k < k_t} ∪ {k_t}` associated to a
nonempty finite set `S` with maximum `k_t = S.max'` (empty when `S = ∅`). -/
@[expose]
noncomputable def diffSetS (S : Finset ℕ) : Finset ℕ :=
  if hS : S.Nonempty then
    let kt := S.max' hS
    insert kt ((S.erase kt).image (kt - ·))
  else ∅

/-- Explicit formula for `diffSetS S` when `S.Nonempty`. -/
theorem diffSetS_def {S : Finset ℕ} (hS : S.Nonempty) :
    diffSetS S = insert (S.max' hS) ((S.erase (S.max' hS)).image (S.max' hS - ·)) := by
  rw [diffSetS, dite_eq_left hS]

/-- Membership characterization for `diffSetS S` when `S.Nonempty`. -/
theorem mem_diffSetS_iff {S : Finset ℕ} (hS : S.Nonempty) (d : ℕ) :
    d ∈ diffSetS S ↔ d = S.max' hS ∨ ∃ k ∈ S, k < S.max' hS ∧ S.max' hS - k = d := by
  rw [diffSetS_def hS, Finset.mem_insert, Finset.mem_image]
  refine or_congr_right ?_
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Finset.mem_erase.mp hk with ⟨hne, hkS⟩
    exact ⟨k, hkS, lt_of_le_of_ne (Finset.le_max' S k hkS) hne, rfl⟩
  · rintro ⟨k, hkS, hlt, rfl⟩
    exact ⟨k, Finset.mem_erase.mpr ⟨hlt.ne, hkS⟩, rfl⟩

/-- If `S` is a subtraction set, then `diffSetS S` is also a subtraction set. -/
theorem IsSubtractionSet.diffSetS {S : Finset ℕ} (hS : IsSubtractionSet S) :
    IsSubtractionSet (diffSetS S) := by
  refine ⟨⟨S.max' hS.nonempty, (mem_diffSetS_iff hS.nonempty _).mpr (Or.inl rfl)⟩, fun d hd ↦ ?_⟩
  rcases (mem_diffSetS_iff hS.nonempty d).mp hd with rfl | ⟨k, _, hlt, rfl⟩
  · exact hS.max'_pos
  · exact Nat.sub_pos_of_lt hlt

/-- `diffSetS S` has the same cardinality as `S` for any subtraction set `S`. -/
theorem card_diffSetS {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (diffSetS S).card = S.card := by
  set kt := S.max' hS.nonempty
  have hnot : kt ∉ (S.erase kt).image (kt - ·) := by
    rw [Finset.mem_image]
    rintro ⟨k, hk, heq⟩
    have hk_pos : 0 < k := hS.pos_of_mem (Finset.mem_of_mem_erase hk)
    have hle : k ≤ kt := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
    omega
  have hinj : Set.InjOn (kt - ·) (S.erase kt : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_le : a ≤ kt := Finset.le_max' S a (Finset.mem_of_mem_erase ha)
    have hb_le : b ≤ kt := Finset.le_max' S b (Finset.mem_of_mem_erase hb)
    omega
  rw [diffSetS_def hS.nonempty, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (S.max'_mem hS.nonempty)]
  have hcard : 0 < S.card := hS.card_pos
  omega

/-- Rewriting `charPolyS S` in terms of the complement differences `d_i = k_t - k_i` (`1 ≤ i < t`)
and `d_t = k_t`. -/
theorem charPolyS_eq_diffSetS {S : Finset ℕ} (hS : S.Nonempty) :
    charPolyS S =
      C (S.card : ℂ) * X ^ (S.max' hS) +
        (∑ d ∈ (S.erase (S.max' hS)).image (S.max' hS - ·), X ^ d) + 1 := by
  set kt := S.max' hS
  have hinj : Set.InjOn (kt - ·) (S.erase kt : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_le : a ≤ kt := Finset.le_max' S a (Finset.mem_of_mem_erase ha)
    have hb_le : b ≤ kt := Finset.le_max' S b (Finset.mem_of_mem_erase hb)
    omega
  rw [charPolyS_def hS, ← Finset.add_sum_erase S (fun k ↦ (X : ℂ[X]) ^ (kt - k)) (S.max'_mem hS),
    Nat.sub_self, pow_zero, Finset.sum_image hinj]
  ring

/-- A natural number `d` divides every element of `diffSetS S` if and only if it divides every
element of `S`. -/
theorem dvd_diffSetS_iff (S : Finset ℕ) (d : ℕ) :
    (∀ x ∈ diffSetS S, d ∣ x) ↔ ∀ k ∈ S, d ∣ k := by
  by_cases hS : S.Nonempty
  · set kt := S.max' hS
    constructor
    · intro hx k hkS
      have hdkt : d ∣ kt := hx kt ((mem_diffSetS_iff hS kt).mpr (Or.inl rfl))
      by_cases hkt : k = kt
      · exact hkt ▸ hdkt
      · have hk_lt : k < kt := lt_of_le_of_ne (Finset.le_max' S k hkS) hkt
        have hdsub : d ∣ kt - k :=
          hx (kt - k) ((mem_diffSetS_iff hS (kt - k)).mpr (Or.inr ⟨k, hkS, hk_lt, rfl⟩))
        have hkeq : k = kt - (kt - k) := by omega
        rw [hkeq]
        exact Nat.dvd_sub hdkt hdsub
    · intro hk x hx
      rcases (mem_diffSetS_iff hS x).mp hx with rfl | ⟨k, hkS, _, rfl⟩
      · exact hk kt (S.max'_mem hS)
      · exact Nat.dvd_sub (hk kt (S.max'_mem hS)) (hk k hkS)
  · rw [diffSetS, dite_eq_right hS]
    simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- `diffSetS S` has the exact same greatest common divisor as `S`. -/
theorem gcdS_diffSetS_eq_gcdS (S : Finset ℕ) : gcdS (diffSetS S) = gcdS S := by
  apply Nat.dvd_antisymm
  · simp only [gcdS_def, Finset.dvd_gcd_iff]
    intro k hk
    exact ((dvd_diffSetS_iff S (gcdS (diffSetS S))).mp fun x hx ↦ gcdS_dvd_of_mem hx) k hk
  · simp only [gcdS_def, Finset.dvd_gcd_iff]
    intro x hx
    exact ((dvd_diffSetS_iff S (gcdS S)).mpr fun k hk ↦ gcdS_dvd_of_mem hk) x hx

/-- `S` has GCD `1` if and only if every common divisor of `S.max' hS` and all differences
`S.max' hS - k` (`k ∈ S`) equals `1`. -/
theorem gcdS_eq_one_iff_forall_dvd_sub {S : Finset ℕ} (hS : S.Nonempty) :
    gcdS S = 1 ↔ ∀ d : ℕ, (∀ k ∈ S, d ∣ S.max' hS - k) → d ∣ S.max' hS → d = 1 := by
  rw [← gcdS_diffSetS_eq_gcdS S, gcdS_def]
  constructor
  · intro hgcd d hdsub hdmax
    have hd_all : ∀ x ∈ diffSetS S, d ∣ x := by
      intro x hx
      rcases (mem_diffSetS_iff hS x).mp hx with rfl | ⟨k, hkS, _, rfl⟩
      · exact hdmax
      · exact hdsub k hkS
    have hd_dvd : d ∣ (diffSetS S).gcd id := Finset.dvd_gcd fun x hx ↦ hd_all x hx
    rw [hgcd] at hd_dvd
    exact Nat.dvd_one.mp hd_dvd
  · intro h
    refine h ((diffSetS S).gcd id) (fun k hkS ↦ ?_) ?_
    · by_cases hkt : k = S.max' hS
      · rw [hkt, Nat.sub_self]
        exact dvd_zero _
      · have hlt : k < S.max' hS := lt_of_le_of_ne (Finset.le_max' S k hkS) hkt
        exact Finset.gcd_dvd ((mem_diffSetS_iff hS _).mpr (Or.inr ⟨k, hkS, hlt, rfl⟩))
    · exact Finset.gcd_dvd ((mem_diffSetS_iff hS _).mpr (Or.inl rfl))

/-- Every element of `S` is odd if and only if `S.max' hS` is odd and every complement difference
`S.max' hS - k` (`k ∈ S.erase (S.max' hS)`) is even. -/
theorem forall_odd_iff_diffSetS {S : Finset ℕ} (hS : S.Nonempty) :
    (∀ k ∈ S, Odd k) ↔ Odd (S.max' hS) ∧ ∀ k ∈ S.erase (S.max' hS), Even (S.max' hS - k) := by
  set kt := S.max' hS
  constructor
  · intro hodd
    refine ⟨hodd kt (S.max'_mem hS), fun k hk ↦ ?_⟩
    have hle : k ≤ kt := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
    rcases hodd kt (S.max'_mem hS) with ⟨a, ha⟩
    rcases hodd k (Finset.mem_of_mem_erase hk) with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  · rintro ⟨hkt, heven⟩ k hkS
    by_cases hk : k = kt
    · exact hk ▸ hkt
    · have hmem : k ∈ S.erase kt := Finset.mem_erase.mpr ⟨hk, hkS⟩
      have hle : k ≤ kt := Finset.le_max' S k hkS
      rcases hkt with ⟨a, ha⟩
      rcases heven k hmem with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩

/-- Under `gcdS S = 1`, if every proper complement difference `S.max' hS - k` is even, then all
elements of `S` (including `S.max' hS`) must be odd. -/
theorem forall_odd_of_gcdS_eq_one_of_forall_even_sub {S : Finset ℕ} (hS : S.Nonempty)
    (hgcd : gcdS S = 1) (heven : ∀ k ∈ S.erase (S.max' hS), Even (S.max' hS - k)) :
    ∀ k ∈ S, Odd k := by
  rw [forall_odd_iff_diffSetS hS]
  refine ⟨?_, heven⟩
  rw [← Nat.not_even_iff_odd]
  intro hkt_even
  have h2_all : ∀ x ∈ diffSetS S, 2 ∣ x := by
    intro x hx
    rcases (mem_diffSetS_iff hS x).mp hx with rfl | ⟨k, hkS, hlt, rfl⟩
    · exact even_iff_two_dvd.mp hkt_even
    · exact even_iff_two_dvd.mp (heven k (Finset.mem_erase.mpr ⟨hlt.ne, hkS⟩))
  have h2_gcd : 2 ∣ gcdS (diffSetS S) := Finset.dvd_gcd fun x hx ↦ h2_all x hx
  rw [gcdS_diffSetS_eq_gcdS, hgcd] at h2_gcd
  omega

/-! ### 2. Roots of the general characteristic polynomial -/

private lemma pow_natGcd_eq_one {M : Type*} [Monoid M] {u : M} {a b : ℕ}
    (ha : u ^ a = 1) (hb : u ^ b = 1) : u ^ (Nat.gcd a b) = 1 := by
  induction a, b using Nat.gcd.induction generalizing u with
  | H0 b => simpa using hb
  | H1 a b ha_pos ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv : u ^ (a * (b / a) + b % a) = u ^ b := by rw [Nat.div_add_mod]
    rw [pow_add, pow_mul, ha, one_pow, one_mul] at hdiv
    exact hdiv.trans hb

private lemma pow_gcdS_eq_one {M : Type*} [Monoid M] {u : M} (S : Finset ℕ)
    (h : ∀ k ∈ S, u ^ k = 1) : u ^ gcdS S = 1 := by
  classical
  rw [gcdS_def]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.gcd_insert]
    exact pow_natGcd_eq_one (h a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- Every complex root `z` of `charPolyS S` satisfies `‖z‖ ≤ 1`. -/
theorem norm_le_one_of_isRoot_charPolyS {S : Finset ℕ} (hS : IsSubtractionSet S) {z : ℂ}
    (hz : (charPolyS S).IsRoot z) : ‖z‖ ≤ 1 := by
  by_contra! hgt
  set kt := S.max' hS.nonempty
  have heval : (S.card : ℂ) * z ^ kt + ∑ k ∈ S, z ^ (kt - k) = 0 := by
    rw [← charPolyS_eval hS.nonempty z]
    exact hz.eq_zero
  have hmain : (S.card : ℂ) * z ^ kt = -∑ k ∈ S, z ^ (kt - k) := eq_neg_of_add_eq_zero_left heval
  have hnorm_lhs : ‖(S.card : ℂ) * z ^ kt‖ = (S.card : ℝ) * ‖z‖ ^ kt := by
    rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hnorm_rhs : ‖-∑ k ∈ S, z ^ (kt - k)‖ < (S.card : ℝ) * ‖z‖ ^ kt := by
    rw [norm_neg]
    calc
      ‖∑ k ∈ S, z ^ (kt - k)‖ ≤ ∑ k ∈ S, ‖z ^ (kt - k)‖ := norm_sum_le S _
      _ = ∑ k ∈ S, ‖z‖ ^ (kt - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ norm_pow z (kt - k)
      _ < ∑ _ ∈ S, ‖z‖ ^ kt := by
        refine Finset.sum_lt_sum_of_nonempty hS.nonempty fun k hk ↦ ?_
        have hlt : kt - k < kt := Nat.sub_lt hS.max'_pos (hS.pos_of_mem hk)
        exact pow_lt_pow_right₀ hgt hlt
      _ = (S.card : ℝ) * ‖z‖ ^ kt := by simp [nsmul_eq_mul]
  rw [hmain] at hnorm_lhs
  linarith

private lemma charPolyS_unit_circle_terms {S : Finset ℕ} (hS : IsSubtractionSet S) {z : ℂ}
    (hz : (charPolyS S).IsRoot z) (hnorm : ‖z‖ = 1) :
    z ^ (S.max' hS.nonempty) = -1 ∧ ∀ k ∈ S, z ^ (S.max' hS.nonempty - k) = 1 := by
  set kt := S.max' hS.nonempty
  have heval : (S.card : ℂ) * z ^ kt + ∑ k ∈ S, z ^ (kt - k) = 0 := by
    rw [← charPolyS_eval hS.nonempty z]
    exact hz.eq_zero
  set u : ℂ := -(z ^ kt)
  have hu_norm : ‖u‖ = 1 := by simp [u, hnorm]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu_norm])
  have hsum_u : ∑ k ∈ S, z ^ (kt - k) = (S.card : ℂ) * u := by
    have h1 : ∑ k ∈ S, z ^ (kt - k) = -((S.card : ℂ) * z ^ kt) := eq_neg_of_add_eq_zero_right heval
    rw [h1]
    simp [u]
  have hsum_inv : ∑ k ∈ S, u⁻¹ * z ^ (kt - k) = (S.card : ℂ) := by
    rw [← Finset.mul_sum, hsum_u, ← mul_assoc, mul_comm u⁻¹ (S.card : ℂ), mul_assoc,
      inv_mul_cancel₀ hu_ne, mul_one]
  have hre_sum : ∑ k ∈ S, (u⁻¹ * z ^ (kt - k)).re = (S.card : ℝ) := by
    have h := congrArg Complex.re hsum_inv
    simpa [Complex.re_sum] using h
  have hterm_norm : ∀ k ∈ S, ‖u⁻¹ * z ^ (kt - k)‖ = 1 := by
    intro k _
    rw [norm_mul, norm_inv, hu_norm, inv_one, one_mul, norm_pow, hnorm, one_pow]
  have hterm_le : ∀ k ∈ S, (u⁻¹ * z ^ (kt - k)).re ≤ 1 := by
    intro k hk
    exact (Complex.re_le_norm _).trans_eq (hterm_norm k hk)
  have hterm_re : ∀ k ∈ S, (u⁻¹ * z ^ (kt - k)).re = 1 := by
    by_contra! hne
    obtain ⟨k₀, hk₀, hne₀⟩ := hne
    have hlt₀ : (u⁻¹ * z ^ (kt - k₀)).re < 1 := lt_of_le_of_ne (hterm_le k₀ hk₀) hne₀
    have hlt_sum : ∑ k ∈ S, (u⁻¹ * z ^ (kt - k)).re < ∑ _ ∈ S, (1 : ℝ) :=
      Finset.sum_lt_sum (fun k hk ↦ hterm_le k hk) ⟨k₀, hk₀, hlt₀⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt_sum
    linarith
  have hterm_one : ∀ k ∈ S, u⁻¹ * z ^ (kt - k) = 1 := by
    intro k hk
    set w := u⁻¹ * z ^ (kt - k)
    have hre1 : w.re = 1 := hterm_re k hk
    have hnorm1 : ‖w‖ = 1 := hterm_norm k hk
    have him2 : w.im ^ 2 = 0 := by
      have hsq := Complex.sq_norm_sub_sq_re w
      rw [hnorm1, hre1] at hsq
      linarith
    have him0 : w.im = 0 := sq_eq_zero_iff.mp him2
    exact Complex.ext hre1 him0
  have hterm_u : ∀ k ∈ S, z ^ (kt - k) = u := by
    intro k hk
    have h := congrArg (u * ·) (hterm_one k hk)
    simpa [← mul_assoc, mul_inv_cancel₀ hu_ne] using h
  have hu_one : u = 1 := by
    have hkt := hterm_u kt (S.max'_mem hS.nonempty)
    rw [Nat.sub_self, pow_zero] at hkt
    exact hkt.symm
  refine ⟨?_, fun k hk ↦ (hterm_u k hk).trans hu_one⟩
  have hneg : -u = -1 := congrArg Neg.neg hu_one
  simpa [u] using hneg

/-- `-1` is a root of `charPolyS S` if and only if every element of `S` is odd. -/
theorem isRoot_charPolyS_neg_one_iff {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).IsRoot (-1) ↔ ∀ k ∈ S, Odd k := by
  constructor
  · intro hz
    have hunit := charPolyS_unit_circle_terms hS hz (by simp)
    intro k hk
    have hle : k ≤ S.max' hS.nonempty := Finset.le_max' S k hk
    have hk_pow : (-1 : ℂ) ^ k = -1 := by
      calc
        (-1 : ℂ) ^ k = (-1 : ℂ) ^ k * 1 := (mul_one _).symm
        _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (S.max' hS.nonempty - k) := by rw [hunit.2 k hk]
        _ = (-1 : ℂ) ^ (k + (S.max' hS.nonempty - k)) := (pow_add _ _ _).symm
        _ = (-1 : ℂ) ^ (S.max' hS.nonempty) := by rw [Nat.add_sub_cancel' hle]
        _ = -1 := hunit.1
    rw [← Nat.not_even_iff_odd]
    intro heven
    rw [heven.neg_one_pow] at hk_pow
    norm_num at hk_pow
  · intro hodd
    set kt := S.max' hS.nonempty
    have hkt : Odd kt := hodd kt (S.max'_mem hS.nonempty)
    rw [Polynomial.IsRoot, charPolyS_eval hS.nonempty (-1), hkt.neg_one_pow, mul_neg_one]
    have hsum : ∑ k ∈ S, (-1 : ℂ) ^ (kt - k) = (S.card : ℂ) := by
      have h1 : ∀ k ∈ S, (-1 : ℂ) ^ (kt - k) = 1 := by
        intro k hk
        have hle : k ≤ kt := Finset.le_max' S k hk
        rcases hkt with ⟨a, ha⟩
        rcases hodd k hk with ⟨b, hb⟩
        have heven : Even (kt - k) := ⟨a - b, by omega⟩
        exact heven.neg_one_pow
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, neg_add_cancel]

/-- Under `gcdS S = 1`, a complex root `z` of `charPolyS S` has `‖z‖ = 1` if and only if
`z = -1` and every element of `S` is odd. -/
theorem norm_eq_one_of_isRoot_charPolyS_iff {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) {z : ℂ} (hz : (charPolyS S).IsRoot z) :
    ‖z‖ = 1 ↔ z = -1 ∧ ∀ k ∈ S, Odd k := by
  constructor
  · intro hnorm
    have hunit := charPolyS_unit_circle_terms hS hz hnorm
    have hpow : ∀ k ∈ S, z ^ k = -1 := by
      intro k hk
      have hle : k ≤ S.max' hS.nonempty := Finset.le_max' S k hk
      calc
        z ^ k = z ^ k * 1 := (mul_one _).symm
        _ = z ^ k * z ^ (S.max' hS.nonempty - k) := by rw [hunit.2 k hk]
        _ = z ^ (k + (S.max' hS.nonempty - k)) := (pow_add _ _ _).symm
        _ = z ^ (S.max' hS.nonempty) := by rw [Nat.add_sub_cancel' hle]
        _ = -1 := hunit.1
    have hsq : (z ^ 2) ^ gcdS S = 1 := pow_gcdS_eq_one S fun k hk ↦ by
      rw [← pow_mul, mul_comm 2 k, pow_mul, hpow k hk]
      norm_num
    rw [hgcd, pow_one] at hsq
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact absurd hz.eq_zero (charPolyS_eval_one_ne_zero hS.nonempty)
    · exact ⟨rfl, (isRoot_charPolyS_neg_one_iff hS).mp hz⟩
  · rintro ⟨rfl, _⟩
    simp

/-- Under `gcdS S = 1`, every complex root `z ≠ -1` of `charPolyS S` lies strictly inside the
open unit disc (`‖z‖ < 1`). -/
theorem norm_lt_one_of_isRoot_charPolyS_of_ne_neg_one {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) {z : ℂ} (hz : (charPolyS S).IsRoot z) (hne : z ≠ -1) : ‖z‖ < 1 := by
  have hle := norm_le_one_of_isRoot_charPolyS hS hz
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  exact ((norm_eq_one_of_isRoot_charPolyS_iff hS hgcd hz).mp heq).1

/-- If `gcdS S = 1` and `S` contains at least one even element, then every complex root `z` of
`charPolyS S` satisfies `‖z‖ < 1`. -/
theorem forall_root_norm_lt_one_of_exists_even {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (heven : ∃ k ∈ S, Even k) :
    ∀ z : ℂ, (charPolyS S).IsRoot z → ‖z‖ < 1 := by
  intro z hz
  refine lt_of_le_of_ne (norm_le_one_of_isRoot_charPolyS hS hz) fun heq ↦ ?_
  have hodd := ((norm_eq_one_of_isRoot_charPolyS_iff hS hgcd hz).mp heq).2
  obtain ⟨k, hkS, hk_even⟩ := heven
  exact (Nat.not_odd_iff_even.mpr hk_even) (hodd k hkS)

/-! ### 3. Main convergence theorem for general subtraction sets -/

/-- If `S` is a subtraction set with `gcdS S = 1` and at least one even element, then
`subtractionSeq S` converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_half_of_exists_even {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (heven : ∃ k ∈ S, Even k) :
    Tendsto (subtractionSeq S) atTop (nhds (1 / 2)) :=
  tendsto_subtractionSeq_half_of_forall_root_norm_lt_one hS
    (forall_root_norm_lt_one_of_exists_even hS hgcd heven)

/-- Winning-probability formulation of `tendsto_subtractionSeq_half_of_exists_even`: if `S` is a
subtraction set with `gcdS S = 1` and at least one even element, then `subtractionWinProb S`
converges to `1 / 2`. -/
theorem tendsto_subtractionWinProb_half_of_exists_even {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (heven : ∃ k ∈ S, Even k) :
    Tendsto (subtractionWinProb S) atTop (nhds (1 / 2)) := by
  refine (tendsto_subtractionSeq_half_of_exists_even hS hgcd heven).congr fun n ↦ ?_
  exact (subtractionWinProb_eq_subtractionSeq hS n).symm

/-- Without assuming `gcdS S = 1`, `subtractionSeq S` converges to `1 / 2` whenever `divGcdS S`
contains an even element (equivalently, some `k ∈ S` satisfies `Even (k / gcdS S)`). -/
theorem tendsto_subtractionSeq_half_of_exists_even_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S)
    (heven : ∃ k ∈ divGcdS S, Even k) :
    Tendsto (subtractionSeq S) atTop (nhds (1 / 2)) :=
  (tendsto_subtractionSeq_iff_divGcdS hS (1 / 2)).mpr
    (tendsto_subtractionSeq_half_of_exists_even hS.divGcdS (gcdS_divGcdS hS) heven)

/-! ### 4. Quotient polynomial `χ_S(x) / (x + 1)` and alternating limit coefficient -/

/-- The quotient polynomial `χ_S(x) / (x + 1)` in the all-odd case, written using the ascending
interval count `(S.filter (fun k ↦ k_t - k ≤ i)).card` of complement differences `k_t - k ≤ i`.
-/
@[expose]
noncomputable def quotPolyS (S : Finset ℕ) : ℂ[X] :=
  if hS : S.Nonempty then
    let kt := S.max' hS
    ∑ i ∈ Finset.range kt,
      C (((S.filter (fun k ↦ kt - k ≤ i)).card : ℂ) * (-1 : ℂ) ^ i) * X ^ i
  else 0

/-- Explicit formula for `quotPolyS S` when `S.Nonempty`. -/
theorem quotPolyS_def {S : Finset ℕ} (hS : S.Nonempty) :
    quotPolyS S =
      ∑ i ∈ Finset.range (S.max' hS),
        C (((S.filter (fun k ↦ S.max' hS - k ≤ i)).card : ℂ) * (-1 : ℂ) ^ i) * X ^ i := by
  rw [quotPolyS, dite_eq_left hS]

/-- Double-sum representation of `quotPolyS S` over `k ∈ S` and `i ∈ [k_t - k, k_t)`. -/
theorem quotPolyS_eq_sum_Ico {S : Finset ℕ} (hS : S.Nonempty) :
    quotPolyS S =
      ∑ k ∈ S, ∑ i ∈ Finset.Ico (S.max' hS - k) (S.max' hS), C ((-1 : ℂ) ^ i) * X ^ i := by
  set kt := S.max' hS
  rw [quotPolyS_def hS]
  have hrow : ∀ k ∈ S,
      ∑ i ∈ Finset.Ico (kt - k) kt, C ((-1 : ℂ) ^ i) * X ^ i =
        ∑ i ∈ Finset.range kt,
          if kt - k ≤ i then C ((-1 : ℂ) ^ i) * X ^ i else 0 := by
    intro k _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, and_comm]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast, map_mul, mul_assoc]

/-- Coefficient formula for `quotPolyS S` when `S.Nonempty`. -/
theorem quotPolyS_coeff {S : Finset ℕ} (hS : S.Nonempty) (i : ℕ) :
    (quotPolyS S).coeff i =
      if i < S.max' hS then
        ((S.filter (fun k ↦ S.max' hS - k ≤ i)).card : ℂ) * (-1 : ℂ) ^ i
      else 0 := by
  rw [quotPolyS_def hS, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right hji.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < S.max' hS := Finset.mem_range.mp hj
    rw [ite_eq_right]
    intro hji
    exact hi (hji ▸ hj_lt)

private lemma sum_Ico_neg_one_pow_mul_X_add_one {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, C ((-1 : ℂ) ^ i) * X ^ i) * (X + 1) =
      C ((-1 : ℂ) ^ a) * X ^ a - C ((-1 : ℂ) ^ b) * X ^ b := by
  let f : ℕ → ℂ[X] := fun i ↦ C ((-1 : ℂ) ^ i) * X ^ i
  have hterm : ∀ i : ℕ, f i * (X + 1) = f i - f (i + 1) := by
    intro i
    simp only [f, pow_succ, mul_neg, mul_one, map_neg]
    ring
  rw [Finset.sum_mul]
  have hcongr : ∑ i ∈ Finset.Ico a b, f i * (X + 1) = ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  change ∑ i ∈ Finset.Ico a b, f i * (X + 1) = f a - f b
  rw [hcongr]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab hcongr
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]
    ring

/-- **Quotient factorization identity.** When `S` is an all-odd subtraction set,
`quotPolyS S * (X + 1) = charPolyS S`. -/
theorem quotPolyS_mul_X_add_one {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) :
    quotPolyS S * (X + 1) = charPolyS S := by
  set kt := S.max' hS.nonempty
  have hkt : Odd kt := hodd kt (S.max'_mem hS.nonempty)
  rw [quotPolyS_eq_sum_Ico hS.nonempty, Finset.sum_mul, charPolyS_def hS.nonempty]
  have hterm : ∀ k ∈ S,
      (∑ i ∈ Finset.Ico (kt - k) kt, C ((-1 : ℂ) ^ i) * X ^ i) * (X + 1) =
        X ^ kt + X ^ (kt - k) := by
    intro k hk
    have hle : kt - k ≤ kt := Nat.sub_le kt k
    have heven : Even (kt - k) := by
      rcases hkt with ⟨a, ha⟩
      rcases hodd k hk with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    rw [sum_Ico_neg_one_pow_mul_X_add_one hle, heven.neg_one_pow, hkt.neg_one_pow,
      map_one, one_mul, map_neg, map_one]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Polynomial.C_eq_natCast]

/-- Evaluating `quotPolyS S` at `-1` yields `∑ k ∈ S, (k : ℂ)` for every nonempty `S`. -/
theorem quotPolyS_eval_neg_one {S : Finset ℕ} (hS : S.Nonempty) :
    (quotPolyS S).eval (-1) = ∑ k ∈ S, (k : ℂ) := by
  rw [quotPolyS_eq_sum_Ico hS, ← Polynomial.coe_evalRingHom]
  simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h1 : ∀ i ∈ Finset.Ico (S.max' hS - k) (S.max' hS), (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
    intro i _
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hle : k ≤ S.max' hS := Finset.le_max' S k hk
  exact congrArg Nat.cast (by omega)

/-- Derivative of `charPolyS S` evaluated at `-1` equals `∑ k ∈ S, (k : ℂ)` in the all-odd case.
-/
theorem derivative_charPolyS_eval_neg_one {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) :
    (Polynomial.derivative (charPolyS S)).eval (-1) = ∑ k ∈ S, (k : ℂ) := by
  have hfac := congrArg Polynomial.derivative (quotPolyS_mul_X_add_one hS hodd)
  rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, mul_one] at hfac
  have heval := congrArg (Polynomial.eval (-1)) hfac
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    neg_add_cancel, mul_zero, zero_add] at heval
  rw [← heval, quotPolyS_eval_neg_one hS.nonempty]

/-- For every all-odd subtraction set `S`, `-1` is a simple root of `charPolyS S`. -/
theorem rootMultiplicity_charPolyS_neg_one_of_forall_odd {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) :
    (charPolyS S).rootMultiplicity (-1) = 1 := by
  have hne := charPolyS_ne_zero hS
  have hroot : (charPolyS S).IsRoot (-1) := (isRoot_charPolyS_neg_one_iff hS).mpr hodd
  have hpos : 0 < (charPolyS S).rootMultiplicity (-1) :=
    (Polynomial.rootMultiplicity_pos hne).mpr hroot
  have hderiv_ne : (Polynomial.derivative (charPolyS S)).eval (-1) ≠ 0 := by
    rw [derivative_charPolyS_eval_neg_one hS hodd, ← Nat.cast_sum, Nat.cast_ne_zero]
    have hsum_pos : 0 < ∑ k ∈ S, k := by
      obtain ⟨k₀, hk₀⟩ := hS.nonempty
      exact lt_of_lt_of_le (hS.pos_of_mem hk₀)
        (Finset.single_le_sum (fun x _ ↦ Nat.zero_le x) hk₀)
    exact hsum_pos.ne'
  have hnot_gt : ¬ 1 < (charPolyS S).rootMultiplicity (-1) := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne]
    exact fun ⟨_, hd⟩ ↦ hderiv_ne hd.eq_zero
  omega

/-- Scaling `quotPolyS S` by `(S.card : ℂ)⁻¹` yields a monic polynomial in the all-odd case. -/
theorem quotPolyS_monic_scaled {S : Finset ℕ} (hS : IsSubtractionSet S) (hodd : ∀ k ∈ S, Odd k) :
    (C ((S.card : ℂ)⁻¹) * quotPolyS S).Monic := by
  have hprod : (C ((S.card : ℂ)⁻¹) * quotPolyS S) * (X + 1) =
      C ((S.card : ℂ)⁻¹) * charPolyS S := by
    rw [mul_assoc, quotPolyS_mul_X_add_one hS hodd]
  exact (Polynomial.monic_X_add_C 1).of_mul_monic_right (hprod ▸ charPolyS_monic_scaled hS)

/-- The alternating-limit offset `α₁` for an all-odd subtraction set `S`:
`α₁ = (∑ i < k_t, j(i) * (-1)^i * (a_i^S - 1/2)) / ∑ k ∈ S, k`, where
`j(i) = (S.filter (fun k ↦ k_t - k ≤ i)).card`. -/
@[expose]
noncomputable def alphaOneGeneral (S : Finset ℕ) : ℝ :=
  if hS : S.Nonempty then
    let kt := S.max' hS
    (∑ i ∈ Finset.range kt,
      (((S.filter (fun k ↦ kt - k ≤ i)).card : ℝ) * (-1 : ℝ) ^ i) *
        (subtractionSeq S i - 1 / 2)) / ∑ k ∈ S, (k : ℝ)
  else 0

/-- Explicit formula for `alphaOneGeneral S` when `S.Nonempty`. -/
theorem alphaOneGeneral_def {S : Finset ℕ} (hS : S.Nonempty) :
    alphaOneGeneral S =
      (∑ i ∈ Finset.range (S.max' hS),
        (((S.filter (fun k ↦ S.max' hS - k ≤ i)).card : ℝ) * (-1 : ℝ) ^ i) *
          (subtractionSeq S i - 1 / 2)) / ∑ k ∈ S, (k : ℝ) := by
  rw [alphaOneGeneral, dite_eq_left hS]

private lemma aeval_funLeft_eval_quotPolyS_zero {S : Finset ℕ} (hS : IsSubtractionSet S)
    (u : ℕ → ℂ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) (quotPolyS S) u 0 =
      ∑ i ∈ Finset.range (S.max' hS.nonempty),
        (((S.filter (fun k ↦ S.max' hS.nonempty - k ≤ i)).card : ℂ) * (-1 : ℂ) ^ i) * u i := by
  rw [quotPolyS_def hS.nonempty]
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    LinearRecurrence.funLeft_succ_pow_apply]
  dsimp only
  rw [zero_add]

private lemma aeval_funLeft_geom_pow (P : ℂ[X]) (c z : ℂ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) P (fun n : ℕ ↦ c * z ^ n) =
      fun n : ℕ ↦ c * P.eval z * z ^ n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    ext n
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, Polynomial.eval_add]
    ring
  | monomial k a =>
    ext n
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Pi.smul_apply, smul_eq_mul, LinearRecurrence.funLeft_succ_pow_apply, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_add]
    ring

private lemma quotPolyS_aeval_sub_half_eq {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) (quotPolyS S)
        (fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)) =
      fun n ↦ (alphaOneGeneral S : ℂ) * (quotPolyS S).eval (-1) * (-1 : ℂ) ^ n := by
  set T := LinearMap.funLeft ℂ ℂ Nat.succ
  set u : ℕ → ℂ := fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)
  set v : ℕ → ℂ := Polynomial.aeval T (quotPolyS S) u
  have hX1 : Polynomial.aeval T (X + 1 : ℂ[X]) v = 0 := by
    have hmul : (X + 1) * quotPolyS S = charPolyS S := by
      rw [mul_comm, quotPolyS_mul_X_add_one hS hodd]
    change Polynomial.aeval T (X + 1 : ℂ[X]) (Polynomial.aeval T (quotPolyS S) u) = 0
    rw [← mul_apply_eq_comp, ← map_mul, hmul]
    have hsol := isSolution_subtractionSeq_sub_half hS
    rw [subtractionRecurrence_def,
      LinearRecurrence.isSolution_ofMonic_iff (charPolyS_monic_scaled hS), map_mul,
      mul_apply_eq_comp] at hsol
    have hinv : (S.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    ext n
    have hn := congrArg (fun f : ℕ → ℂ ↦ f n) hsol
    simp only [Polynomial.aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hn
    exact (mul_eq_zero.mp hn).resolve_left hinv
  have hv_step : ∀ n : ℕ, v (n + 1) = -v n := by
    intro n
    have hn := congrArg (fun f : ℕ → ℂ ↦ f n) hX1
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_one, LinearMap.add_apply,
      Pi.zero_apply] at hn
    change T v n + v n = 0 at hn
    simp only [T, LinearMap.funLeft_apply] at hn
    exact eq_neg_of_add_eq_zero_left hn
  have hv_pow : ∀ n : ℕ, v n = v 0 * (-1 : ℂ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hv_step n, ih, pow_succ]
      ring
  have hv0 : v 0 = (alphaOneGeneral S : ℂ) * (quotPolyS S).eval (-1) := by
    have hsum_real_ne : (∑ k ∈ S, (k : ℝ)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hS.nonempty
      have hpos : (0 : ℝ) < ∑ k ∈ S, (k : ℝ) := by
        have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (hS.pos_of_mem hk₀)
        exact lt_of_lt_of_le hk₀_pos
          (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg k) hk₀)
      exact hpos.ne'
    have hsum_C_eq : (quotPolyS S).eval (-1) = ((∑ k ∈ S, (k : ℝ) : ℝ) : ℂ) := by
      rw [quotPolyS_eval_neg_one hS.nonempty]
      simp
    have hv0_eq : v 0 =
        (((∑ i ∈ Finset.range (S.max' hS.nonempty),
          (((S.filter (fun k ↦ S.max' hS.nonempty - k ≤ i)).card : ℝ) * (-1 : ℝ) ^ i) *
            (subtractionSeq S i - 1 / 2)) : ℝ) : ℂ) := by
      change Polynomial.aeval T (quotPolyS S) u 0 = _
      rw [aeval_funLeft_eval_quotPolyS_zero hS u]
      push_cast [u]
      rfl
    rw [hv0_eq, hsum_C_eq, alphaOneGeneral_def hS.nonempty, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hsum_real_ne]
  ext n
  rw [hv_pow n, hv0]

/-- In the all-odd coprime case, `subtractionSeq S n - 1 / 2 - alphaOneGeneral S * (-1) ^ n`
converges to `0` as `n → ∞`. -/
theorem tendsto_sub_half_sub_alphaOneGeneral_mul_neg_one_pow {S : Finset ℕ}
    (hS : IsSubtractionSet S) (hgcd : gcdS S = 1) (hodd : ∀ k ∈ S, Odd k) :
    Tendsto (fun n : ℕ ↦ subtractionSeq S n - 1 / 2 - alphaOneGeneral S * (-1 : ℝ) ^ n)
      atTop (nhds 0) := by
  set Q : ℂ[X] := C ((S.card : ℂ)⁻¹) * quotPolyS S
  have hQ_monic : Q.Monic := quotPolyS_monic_scaled hS hodd
  set w : ℕ → ℂ := fun n ↦
    ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ) - (alphaOneGeneral S : ℂ) * (-1 : ℂ) ^ n
  have hw_sol : (LinearRecurrence.ofMonic Q).IsSolution w := by
    rw [LinearRecurrence.isSolution_ofMonic_iff hQ_monic]
    have hw_fun : w = (fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)) -
        (fun n ↦ (alphaOneGeneral S : ℂ) * (-1 : ℂ) ^ n) := rfl
    rw [hw_fun, map_sub, sub_eq_zero]
    simp only [Q, map_mul, Polynomial.aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rw [quotPolyS_aeval_sub_half_eq hS hodd, aeval_funLeft_geom_pow]
  have hQ_roots : ∀ z : ℂ, (LinearRecurrence.ofMonic Q).charPoly.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    rw [LinearRecurrence.charPoly_ofMonic hQ_monic] at hz
    have hmul_eval : Q.eval z * (z + 1) = (S.card : ℂ)⁻¹ * (charPolyS S).eval z := by
      have hfac := congrArg (Polynomial.eval z) (quotPolyS_mul_X_add_one hS hodd)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        at hfac
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, hfac]
    have hz_char : (charPolyS S).IsRoot z := by
      have hinv : (S.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
      rw [Polynomial.IsRoot] at hz ⊢
      have h0 : (S.card : ℂ)⁻¹ * (charPolyS S).eval z = 0 := by
        rw [← hmul_eval, hz, zero_mul]
      exact (mul_eq_zero.mp h0).resolve_left hinv
    have hzne : z ≠ -1 := by
      rintro rfl
      have hsum_pos : 0 < ∑ k ∈ S, k := by
        obtain ⟨k₀, hk₀⟩ := hS.nonempty
        exact lt_of_lt_of_le (hS.pos_of_mem hk₀)
          (Finset.single_le_sum (fun x _ ↦ Nat.zero_le x) hk₀)
      have hQ_neg : Q.eval (-1) ≠ 0 := by
        have hinv : (S.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, quotPolyS_eval_neg_one hS.nonempty]
        rw [← Nat.cast_sum]
        exact mul_ne_zero hinv (Nat.cast_ne_zero.mpr hsum_pos.ne')
      exact hQ_neg hz
    exact norm_lt_one_of_isRoot_charPolyS_of_ne_neg_one hS hgcd hz_char hzne
  have hC : Tendsto w atTop (nhds 0) :=
    tendsto_zero_of_isSolution_of_forall_norm_lt_one (LinearRecurrence.ofMonic Q) hQ_roots hw_sol
  have hre := (Complex.continuous_re.continuousAt.tendsto).comp hC
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_def, w]
  have hpow : (((-1 : ℝ) ^ n : ℝ) : ℂ) = (-1 : ℂ) ^ n := by push_cast; rfl
  rw [← hpow]
  norm_cast

/-- In the all-odd coprime case, the even subsequence `n ↦ subtractionSeq S (2 * n)` converges to
`1 / 2 + alphaOneGeneral S`. -/
theorem tendsto_subtractionSeq_even_of_forall_odd {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (hodd : ∀ k ∈ S, Odd k) :
    Tendsto (fun n : ℕ ↦ subtractionSeq S (2 * n)) atTop (nhds (1 / 2 + alphaOneGeneral S)) := by
  have hmul : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hcomp := (tendsto_sub_half_sub_alphaOneGeneral_mul_neg_one_pow hS hgcd hodd).comp hmul
  have hadd := hcomp.add (tendsto_const_nhds (x := 1 / 2 + alphaOneGeneral S))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, pow_mul, neg_one_sq, one_pow, mul_one]
  ring

/-- In the all-odd coprime case, the odd subsequence `n ↦ subtractionSeq S (2 * n + 1)` converges
to `1 / 2 - alphaOneGeneral S`. -/
theorem tendsto_subtractionSeq_odd_of_forall_odd {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (hodd : ∀ k ∈ S, Odd k) :
    Tendsto (fun n : ℕ ↦ subtractionSeq S (2 * n + 1)) atTop
      (nhds (1 / 2 - alphaOneGeneral S)) := by
  have hmul : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hcomp := (tendsto_sub_half_sub_alphaOneGeneral_mul_neg_one_pow hS hgcd hodd).comp hmul
  have hadd := hcomp.add (tendsto_const_nhds (x := 1 / 2 - alphaOneGeneral S))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, mul_neg_one]
  ring

/-- **Binet and Vandermonde identification.** When `S` is an all-odd subtraction set and
`(subtractionRecurrence S).charPoly = ∏ j, (X - C (lam j))` with `lam` injective and `lam j₀ = -1`,
the unique Binet coefficient `A j₀` (and hence the `j₀`-th row of the inverse transposed
Vandermonde recovery vector) equals `(alphaOneGeneral S : ℂ)`. -/
theorem binetCoeff_neg_one_eq_alphaOneGeneral {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) {lam : Fin (subtractionRecurrence S).order → ℂ}
    (hlam : Function.Injective lam)
    (hchar : (subtractionRecurrence S).charPoly =
      ∏ j : Fin (subtractionRecurrence S).order, (X - C (lam j)))
    {j₀ : Fin (subtractionRecurrence S).order} (hj₀ : lam j₀ = -1) :
    (∃! A : Fin (subtractionRecurrence S).order → ℂ,
      (∀ n : ℕ, ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ) = LinearRecurrence.binetSeq A lam n) ∧
        A j₀ = (alphaOneGeneral S : ℂ)) ∧
      ((Matrix.vandermonde lam)ᵀ)⁻¹.mulVec
          (fun i : Fin (subtractionRecurrence S).order ↦ ((subtractionSeq S i - 1 / 2 : ℝ) : ℂ))
          j₀ =
        (alphaOneGeneral S : ℂ) := by
  let u : ℕ → ℂ := fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)
  have hu : (subtractionRecurrence S).IsSolution u := isSolution_subtractionSeq_sub_half hS
  obtain ⟨A, hA_eq, hA_uniq⟩ :=
    LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlam hchar hu
  have hA_j₀ : A j₀ = (alphaOneGeneral S : ℂ) := by
    let T := LinearMap.funLeft ℂ ℂ Nat.succ
    have hbinet_sum : u = ∑ j : Fin (subtractionRecurrence S).order,
        fun n : ℕ ↦ A j * (lam j) ^ n := by
      ext n
      rw [hA_eq n, LinearRecurrence.binetSeq_apply, Finset.sum_apply]
    have hQ_u : Polynomial.aeval T (quotPolyS S) u =
        fun n ↦ A j₀ * (quotPolyS S).eval (-1) * (-1 : ℂ) ^ n := by
      rw [hbinet_sum, map_sum]
      ext n
      rw [Finset.sum_apply]
      have hterm : ∀ j : Fin (subtractionRecurrence S).order,
          Polynomial.aeval T (quotPolyS S) (fun m ↦ A j * (lam j) ^ m) n =
            A j * (quotPolyS S).eval (lam j) * (lam j) ^ n := fun j ↦ by
        rw [aeval_funLeft_geom_pow]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_eq_single j₀]
      · rw [hj₀]
      · intro j _ hne
        have hlam_ne : lam j ≠ -1 := fun heq ↦ hne (hlam (heq.trans hj₀.symm))
        have hroot_E : (subtractionRecurrence S).charPoly.IsRoot (lam j) := by
          rw [Polynomial.IsRoot, hchar, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
        have hroot_char : (charPolyS S).IsRoot (lam j) :=
          (isRoot_subtractionRecurrence_iff hS (lam j)).mp hroot_E
        have hquot_eval : (quotPolyS S).eval (lam j) * (lam j + 1) = 0 := by
          have hfac := congrArg (Polynomial.eval (lam j)) (quotPolyS_mul_X_add_one hS hodd)
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one] at hfac
          rw [hfac, hroot_char.eq_zero]
        have hadd_ne : lam j + 1 ≠ 0 := by
          intro h0
          exact hlam_ne (eq_neg_of_add_eq_zero_left h0)
        rw [(mul_eq_zero.mp hquot_eval).resolve_right hadd_ne, mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    have hev0 := congrArg (fun f : ℕ → ℂ ↦ f 0)
      (hQ_u.symm.trans (quotPolyS_aeval_sub_half_eq hS hodd))
    simp only [pow_zero, mul_one] at hev0
    have hsum_pos : 0 < ∑ k ∈ S, k := by
      obtain ⟨k₀, hk₀⟩ := hS.nonempty
      exact lt_of_lt_of_le (hS.pos_of_mem hk₀)
        (Finset.single_le_sum (fun x _ ↦ Nat.zero_le x) hk₀)
    have hQ_ne : (quotPolyS S).eval (-1) ≠ 0 := by
      rw [quotPolyS_eval_neg_one hS.nonempty, ← Nat.cast_sum, Nat.cast_ne_zero]
      exact hsum_pos.ne'
    exact mul_right_cancel₀ hQ_ne hev0
  have hvand : ((Matrix.vandermonde lam)ᵀ)⁻¹.mulVec
      (fun i : Fin (subtractionRecurrence S).order ↦ u i) = A := by
    have hA_inv := LinearRecurrence.binetCoeff_eq_inv_vandermonde_transpose_mulVec A hlam
    have hinit :
        (fun i : Fin (subtractionRecurrence S).order ↦ LinearRecurrence.binetSeq A lam i) =
          fun i : Fin (subtractionRecurrence S).order ↦ u i := by
      ext i
      exact (hA_eq i).symm
    rw [hinit] at hA_inv
    exact hA_inv.symm
  refine ⟨⟨A, ⟨hA_eq, hA_j₀⟩, fun B ⟨hB_eq, _⟩ ↦ hA_uniq B hB_eq⟩, ?_⟩
  rw [hvand, hA_j₀]

/-- Existence of a distinct-root Binet representation whose `-1`-coefficient equals
`alphaOneGeneral S` whenever `charPolyS S` is separable and `S` is all-odd. -/
theorem exists_binetCoeff_neg_one_eq_alphaOneGeneral {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hodd : ∀ k ∈ S, Odd k) (hsep : (charPolyS S).Separable) :
    ∃ (lam : Fin (subtractionRecurrence S).order → ℂ) (j₀ : Fin (subtractionRecurrence S).order)
      (A : Fin (subtractionRecurrence S).order → ℂ),
      Function.Injective lam ∧
        (subtractionRecurrence S).charPoly =
          ∏ j : Fin (subtractionRecurrence S).order, (X - C (lam j)) ∧
        lam j₀ = -1 ∧
        (∀ n : ℕ, ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ) = LinearRecurrence.binetSeq A lam n) ∧
        A j₀ = (alphaOneGeneral S : ℂ) := by
  let E := subtractionRecurrence S
  have hE_sep : E.charPoly.Separable := by
    rw [charPoly_subtractionRecurrence hS]
    have hinv : (S.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    exact hsep.unit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit hinv))
  have hsplit : E.charPoly.Splits := IsAlgClosed.splits E.charPoly
  have hcard_roots : E.charPoly.roots.card = E.order := by
    rw [← hsplit.natDegree_eq_card_roots,
      Polynomial.natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
  set L := E.charPoly.roots.toList
  have hL_len : L.length = E.order := by
    rw [Multiset.length_toList, hcard_roots]
  have hL_nodup : L.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact Polynomial.nodup_roots hE_sep
  let lam : Fin E.order → ℂ := fun i ↦ L[i.1]'(by omega)
  have hlam : Function.Injective lam := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  have hchar : E.charPoly = ∏ j : Fin E.order, (X - C (lam j)) := by
    have hprod_roots := hsplit.eq_prod_roots_of_monic E.charPoly_monic
    have hmult : Multiset.ofList L = E.charPoly.roots := Multiset.coe_toList _
    rw [hprod_roots, ← hmult, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hL_len]) fun n hn1 hn2 ↦ ?_
    simp [lam]
  have hneg_mem : (-1 : ℂ) ∈ E.charPoly.roots := by
    rw [Polynomial.mem_roots E.charPoly_monic.ne_zero, isRoot_subtractionRecurrence_iff hS]
    exact (isRoot_charPolyS_neg_one_iff hS).mpr hodd
  have hneg_mem_L : (-1 : ℂ) ∈ L := Multiset.mem_toList.mpr hneg_mem
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hneg_mem_L
  let j₀ : Fin E.order := ⟨k, by omega⟩
  have hj₀ : lam j₀ = -1 := hk_eq
  obtain ⟨⟨A, ⟨hA_eq, hA_j₀⟩, _⟩, _⟩ :=
    binetCoeff_neg_one_eq_alphaOneGeneral hS hodd hlam hchar hj₀
  exact ⟨lam, j₀, A, hlam, hchar, hj₀, hA_eq, hA_j₀⟩

/-! ### 5. Conjecture (`Conj:roots`), open question (`Question`), and benchmarks -/

/-- **Simplicity conjecture for all-odd characteristic polynomials.** Whenever `S` is an all-odd
subtraction set with `gcdS S = 1`, all complex roots of `charPolyS S` are simple (i.e.
`charPolyS S` is separable). -/
@[expose]
def AllOddCharPolySimpleRoots : Prop :=
  ∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) → (charPolyS S).Separable

/-- Definitional formula for `AllOddCharPolySimpleRoots`. -/
theorem allOddCharPolySimpleRoots_def :
    AllOddCharPolySimpleRoots =
      (∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) →
        (charPolyS S).Separable) :=
  rfl

/-- Characterization of `AllOddCharPolySimpleRoots` in terms of root multiplicities. -/
theorem allOddCharPolySimpleRoots_iff_rootMultiplicity :
    AllOddCharPolySimpleRoots ↔
      ∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) →
        ∀ z : ℂ, (charPolyS S).IsRoot z → (charPolyS S).rootMultiplicity z = 1 := by
  rw [allOddCharPolySimpleRoots_def]
  refine forall₄_congr fun S hS _ _ ↦ ?_
  have hne := charPolyS_ne_zero hS
  have hsplit : (charPolyS S).Splits := IsAlgClosed.splits (charPolyS S)
  rw [← Polynomial.nodup_roots_iff_of_splits hne hsplit, Multiset.nodup_iff_count_le_one]
  simp only [Polynomial.count_roots]
  constructor
  · intro hle z hz
    have hpos : 0 < (charPolyS S).rootMultiplicity z := (Polynomial.rootMultiplicity_pos hne).mpr hz
    exact le_antisymm (hle z) hpos
  · intro h1 z
    by_cases hz : (charPolyS S).IsRoot z
    · exact (h1 z hz).le
    · rw [Polynomial.rootMultiplicity_eq_zero hz]
      exact zero_le_one

/-- Equivalence with the `diffSetS` parity formulation (`d_t` odd and `d_i` even for
`1 ≤ i < t`). -/
theorem allOddCharPolySimpleRoots_iff_diffSetS :
    AllOddCharPolySimpleRoots ↔
      ∀ (S : Finset ℕ) (hS : IsSubtractionSet S), gcdS S = 1 →
        Odd (S.max' hS.nonempty) →
        (∀ k ∈ S.erase (S.max' hS.nonempty), Even (S.max' hS.nonempty - k)) →
        (charPolyS S).Separable := by
  rw [allOddCharPolySimpleRoots_def]
  refine forall₃_congr fun S hS _ ↦ ?_
  constructor
  · intro h hkt heven
    exact h ((forall_odd_iff_diffSetS hS.nonempty).mpr ⟨hkt, heven⟩)
  · intro h hodd
    have hdiff := (forall_odd_iff_diffSetS hS.nonempty).mp hodd
    exact h hdiff.1 hdiff.2

private lemma charPolyS_eq_comp_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) :
    charPolyS S = (charPolyS (divGcdS S)).comp (X ^ gcdS S) := by
  set d := gcdS S
  have hd_pos : 0 < d := gcdS_pos hS
  have hinj : Set.InjOn (· / d) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    calc
      a = d * (a / d) := (Nat.mul_div_cancel' (gcdS_dvd_of_mem ha)).symm
      _ = d * (b / d) := by rw [hab]
      _ = b := Nat.mul_div_cancel' (gcdS_dvd_of_mem hb)
  have hcard : (divGcdS S).card = S.card := Finset.card_image_of_injOn hinj
  have hmax : (divGcdS S).max' hS.divGcdS.nonempty = S.max' hS.nonempty / d := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro k' hk'
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hk'
      exact Nat.div_le_div_right (Finset.le_max' S k hkS)
    · exact Finset.le_max' (divGcdS S) _ (Finset.mem_image_of_mem _ (S.max'_mem hS.nonempty))
  rw [charPolyS_def hS.nonempty, charPolyS_def hS.divGcdS.nonempty, Polynomial.add_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, hcard, hmax, ← pow_mul,
    Nat.mul_div_cancel' (gcdS_dvd_of_mem (S.max'_mem hS.nonempty))]
  congr 1
  rw [Polynomial.sum_comp, divGcdS_def, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.X_pow_comp, ← pow_mul]
  have hk_dvd : d ∣ k := gcdS_dvd_of_mem hk
  have hmax_dvd : d ∣ S.max' hS.nonempty := gcdS_dvd_of_mem (S.max'_mem hS.nonempty)
  have hsub_dvd : d ∣ S.max' hS.nonempty - k := Nat.dvd_sub hmax_dvd hk_dvd
  have hdiv_sub : S.max' hS.nonempty / d - k / d = (S.max' hS.nonempty - k) / d := by
    obtain ⟨q₁, hq₁⟩ := hmax_dvd
    obtain ⟨q₂, hq₂⟩ := hk_dvd
    have hle : k ≤ S.max' hS.nonempty := Finset.le_max' S k hk
    have hq_le : q₂ ≤ q₁ := by nlinarith
    rw [hq₁, hq₂, Nat.mul_div_right q₁ hd_pos, Nat.mul_div_right q₂ hd_pos,
      ← Nat.mul_sub_left_distrib, Nat.mul_div_right _ hd_pos]
  rw [hdiv_sub, Nat.mul_div_cancel' hsub_dvd]

/-- Under `AllOddCharPolySimpleRoots`, `charPolyS S` is separable for every all-odd subtraction
set `S`, even without assuming `gcdS S = 1`. -/
theorem AllOddCharPolySimpleRoots.separable_of_forall_odd (hconj : AllOddCharPolySimpleRoots)
    {S : Finset ℕ} (hS : IsSubtractionSet S) (hodd : ∀ k ∈ S, Odd k) :
    (charPolyS S).Separable := by
  have hodd' : ∀ k' ∈ divGcdS S, Odd k' := by
    intro k' hk'
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hk'
    have hdvd : gcdS S ∣ k := gcdS_dvd_of_mem hkS
    have hmul : gcdS S * (k / gcdS S) = k := Nat.mul_div_cancel' hdvd
    exact (Nat.odd_mul.mp (hmul ▸ hodd k hkS)).2
  have hsep' := hconj (divGcdS S) hS.divGcdS (gcdS_divGcdS hS) hodd'
  have hne : charPolyS S ≠ 0 := charPolyS_ne_zero hS
  have hsplit : (charPolyS S).Splits := IsAlgClosed.splits (charPolyS S)
  rw [← Polynomial.nodup_roots_iff_of_splits hne hsplit, Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra! hgt
  rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne] at hgt
  rcases hgt with ⟨hz, hdz⟩
  rw [charPolyS_eq_comp_divGcdS hS] at hz hdz
  have hz' : (charPolyS (divGcdS S)).IsRoot (z ^ gcdS S) := by
    simpa [Polynomial.IsRoot, Polynomial.eval_comp] using hz
  have hdz' : (Polynomial.derivative (charPolyS (divGcdS S))).eval (z ^ gcdS S) *
      ((gcdS S : ℂ) * z ^ (gcdS S - 1)) = 0 := by
    have hev := hdz.eq_zero
    simp only [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.derivative_X_pow, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hev
    rw [mul_comm] at hev
    exact hev
  have hz_ne : z ≠ 0 := by
    rintro rfl
    have h0_pow : (0 : ℂ) ^ gcdS S = 0 := zero_pow (gcdS_pos hS).ne'
    rw [h0_pow, Polynomial.IsRoot, charPolyS_eval_zero_eq_one hS.divGcdS] at hz'
    exact one_ne_zero hz'
  have hfactor_ne : (gcdS S : ℂ) * z ^ (gcdS S - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (gcdS_pos hS).ne') (pow_ne_zero _ hz_ne)
  have hderiv_root : (Polynomial.derivative (charPolyS (divGcdS S))).eval (z ^ gcdS S) = 0 :=
    (mul_eq_zero.mp hdz').resolve_right hfactor_ne
  exact hsep'.eval₂_derivative_ne_zero (RingHom.id ℂ) hz'.eq_zero hderiv_root

/-- **Non-vanishing of `α₁` for all-odd coprime subtraction sets.** States that
`alphaOneGeneral S ≠ 0` for every all-odd subtraction set `S` with `gcdS S = 1`. -/
@[expose]
def AllOddAlphaOneNonzero : Prop :=
  ∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) → alphaOneGeneral S ≠ 0

/-- Definitional formula for `AllOddAlphaOneNonzero`. -/
theorem allOddAlphaOneNonzero_def :
    AllOddAlphaOneNonzero =
      (∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) →
        alphaOneGeneral S ≠ 0) :=
  rfl

/-- Equivalence characterization for `AllOddAlphaOneNonzero`. -/
theorem allOddAlphaOneNonzero_iff :
    AllOddAlphaOneNonzero ↔
      ∀ S : Finset ℕ, IsSubtractionSet S → gcdS S = 1 → (∀ k ∈ S, Odd k) →
        alphaOneGeneral S ≠ 0 :=
  Iff.rfl

private lemma tendsto_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun n : ℕ ↦ f (2 * n)) atTop (nhds L))
    (hodd : Tendsto (fun n : ℕ ↦ f (2 * n + 1)) atTop (nhds L)) :
    Tendsto f atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂ + 1, fun m hm ↦ ?_⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : m = 2 * k := by omega
    rw [hk_eq]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

/-- For an all-odd subtraction set `S` with `gcdS S = 1`, `alphaOneGeneral S ≠ 0` if and only if
`subtractionSeq S` does not converge. -/
theorem alphaOneGeneral_ne_zero_iff_not_tendsto {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hgcd : gcdS S = 1) (hodd : ∀ k ∈ S, Odd k) :
    alphaOneGeneral S ≠ 0 ↔ ¬ ∃ L : ℝ, Tendsto (subtractionSeq S) atTop (nhds L) := by
  have hev := tendsto_subtractionSeq_even_of_forall_odd hS hgcd hodd
  have hod := tendsto_subtractionSeq_odd_of_forall_odd hS hgcd hodd
  constructor
  · rintro hne ⟨L, hL⟩
    have hmul2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hmul21 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hL1 : L = 1 / 2 + alphaOneGeneral S := tendsto_nhds_unique (hL.comp hmul2) hev
    have hL2 : L = 1 / 2 - alphaOneGeneral S := tendsto_nhds_unique (hL.comp hmul21) hod
    exact hne (by linarith)
  · intro hnot h0
    rw [h0, add_zero] at hev
    rw [h0, sub_zero] at hod
    exact hnot ⟨1 / 2, tendsto_of_even_odd hev hod⟩

/-- Under `AllOddAlphaOneNonzero`, for every coprime subtraction set `S`, `subtractionSeq S`
converges (necessarily to `1 / 2`) if and only if `S` contains an even element. -/
theorem tendsto_subtractionSeq_iff_exists_even_of_allOddAlphaOneNonzero
    (hq : AllOddAlphaOneNonzero) {S : Finset ℕ} (hS : IsSubtractionSet S) (hgcd : gcdS S = 1) :
    (∃ L : ℝ, Tendsto (subtractionSeq S) atTop (nhds L)) ↔ ∃ k ∈ S, Even k := by
  constructor
  · intro hconv
    by_contra! hodd
    exact ((alphaOneGeneral_ne_zero_iff_not_tendsto hS hgcd hodd).mp (hq S hS hgcd hodd)) hconv
  · intro heven
    exact ⟨1 / 2, tendsto_subtractionSeq_half_of_exists_even hS hgcd heven⟩

/-! ### 6. Benchmark instances and sanity checks -/

/-- For every positive `k`, `charPolyS {k} = X ^ k + 1` is separable over `ℂ`. -/
theorem separable_charPolyS_singleton {k : ℕ} (hk : 0 < k) :
    (charPolyS ({k} : Finset ℕ)).Separable := by
  have hchar : charPolyS ({k} : Finset ℕ) = X ^ k - C ((-1 : ℂˣ) : ℂ) := by
    rw [charPolyS_def (Finset.singleton_nonempty k), Finset.max'_singleton, Finset.card_singleton,
      Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.cast_one, map_one, one_mul,
      Units.val_neg, Units.val_one, map_neg, map_one, sub_neg_eq_add]
  rw [hchar]
  exact Polynomial.separable_X_pow_sub_C_unit (-1 : ℂˣ)
    (Ne.isUnit (Nat.cast_ne_zero.mpr hk.ne'))

/-- Exact value of `alphaOneGeneral` for `S = {1}` (`-1 / 2`). -/
theorem alphaOneGeneral_singleton_one :
    alphaOneGeneral ({1} : Finset ℕ) = -(1 / 2 : ℝ) := by
  rw [alphaOneGeneral_def (Finset.singleton_nonempty 1), Finset.max'_singleton,
    Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, Nat.cast_one, div_one]
  have hfilt : ({1} : Finset ℕ).filter (fun k ↦ 1 - k ≤ 0) = {1} := by decide
  rw [hfilt, Finset.card_singleton, subtractionSeq_singleton one_pos 0]
  norm_num

/-- Exact value of `alphaOneGeneral` for `S = {1, 3}` (`-1 / 2`). -/
theorem alphaOneGeneral_pair_one_three :
    alphaOneGeneral ({1, 3} : Finset ℕ) = -(1 / 2 : ℝ) := by
  have hne : ({1, 3} : Finset ℕ).Nonempty := ⟨1, by simp⟩
  have hmax : ({1, 3} : Finset ℕ).max' hne = 3 :=
    le_antisymm (Finset.max'_le _ _ _ (by simp)) (Finset.le_max' _ _ (by simp))
  rw [alphaOneGeneral_def hne, hmax]
  have hsum_den : ∑ k ∈ ({1, 3} : Finset ℕ), (k : ℝ) = 4 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have h0 : subtractionSeq ({1, 3} : Finset ℕ) 0 = 0 := by
    rw [subtractionSeq_step_pair (by decide) (by decide) 0]
    norm_num
  have h1 : subtractionSeq ({1, 3} : Finset ℕ) 1 = 1 := by
    rw [subtractionSeq_step_pair (by decide) (by decide) 1]
    norm_num
  have h2 : subtractionSeq ({1, 3} : Finset ℕ) 2 = 0 := by
    rw [subtractionSeq_step_pair (by decide) (by decide) 2]
    norm_num
  have hf0 : ({1, 3} : Finset ℕ).filter (fun k ↦ 3 - k ≤ 0) = {3} := by decide
  have hf1 : ({1, 3} : Finset ℕ).filter (fun k ↦ 3 - k ≤ 1) = {3} := by decide
  have hf2 : ({1, 3} : Finset ℕ).filter (fun k ↦ 3 - k ≤ 2) = {1, 3} := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, hf2,
    Finset.card_singleton, Finset.card_pair (by decide), h0, h1, h2, hsum_den]
  norm_num

/-- Exact value of `alphaOneGeneral` for `S = {3, 5}` (`-1 / 8`). -/
theorem alphaOneGeneral_pair_three_five :
    alphaOneGeneral ({3, 5} : Finset ℕ) = -(1 / 8 : ℝ) := by
  have hne : ({3, 5} : Finset ℕ).Nonempty := ⟨3, by simp⟩
  have hmax : ({3, 5} : Finset ℕ).max' hne = 5 :=
    le_antisymm (Finset.max'_le _ _ _ (by simp)) (Finset.le_max' _ _ (by simp))
  rw [alphaOneGeneral_def hne, hmax]
  have hsum_den : ∑ k ∈ ({3, 5} : Finset ℕ), (k : ℝ) = 8 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have ha : ∀ i ∈ Finset.range 5,
      subtractionSeq ({3, 5} : Finset ℕ) i = (1 + (-1 : ℝ) ^ (i / 3 + 1)) / 2 := by
    intro i hi
    rw [subtractionSeq_step_pair (by decide) (by decide) i,
      ite_eq_left (Finset.mem_range.mp hi)]
  have h0 : subtractionSeq ({3, 5} : Finset ℕ) 0 = 0 := by
    rw [ha 0 (by decide)]; norm_num
  have h1 : subtractionSeq ({3, 5} : Finset ℕ) 1 = 0 := by
    rw [ha 1 (by decide)]; norm_num
  have h2 : subtractionSeq ({3, 5} : Finset ℕ) 2 = 0 := by
    rw [ha 2 (by decide)]; norm_num
  have h3 : subtractionSeq ({3, 5} : Finset ℕ) 3 = 1 := by
    rw [ha 3 (by decide)]; norm_num
  have h4 : subtractionSeq ({3, 5} : Finset ℕ) 4 = 1 := by
    rw [ha 4 (by decide)]; norm_num
  have hf0 : ({3, 5} : Finset ℕ).filter (fun k ↦ 5 - k ≤ 0) = {5} := by decide
  have hf1 : ({3, 5} : Finset ℕ).filter (fun k ↦ 5 - k ≤ 1) = {5} := by decide
  have hf2 : ({3, 5} : Finset ℕ).filter (fun k ↦ 5 - k ≤ 2) = {3, 5} := by decide
  have hf3 : ({3, 5} : Finset ℕ).filter (fun k ↦ 5 - k ≤ 3) = {3, 5} := by decide
  have hf4 : ({3, 5} : Finset ℕ).filter (fun k ↦ 5 - k ≤ 4) = {3, 5} := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, hf2, hf3, hf4,
    Finset.card_singleton, Finset.card_pair (by decide), h0, h1, h2, h3, h4, hsum_den]
  norm_num

/-- Benchmark convergence witness: `subtractionSeq {1, 2}` converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_pair_one_two :
    Tendsto (subtractionSeq ({1, 2} : Finset ℕ)) atTop (nhds (1 / 2)) := by
  have hS : IsSubtractionSet ({1, 2} : Finset ℕ) := isSubtractionSet_pair one_pos (by decide)
  have hgcd : gcdS ({1, 2} : Finset ℕ) = 1 := by decide
  have heven : ∃ k ∈ ({1, 2} : Finset ℕ), Even k := ⟨2, by simp, by decide⟩
  exact tendsto_subtractionSeq_half_of_exists_even hS hgcd heven

end Papers.arxiv_2405_19593
