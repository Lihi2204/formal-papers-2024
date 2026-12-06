module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_09716.StabilityEvenSpacing

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Exact Probability That Every Person Is Matched

This module formalizes Section 6 of Kenny Peng, *"Stable Tables"*
(`arXiv:2411.09716v1`), proving Theorem 2, the Figure 2 values and exponential
decay, and the even-table bipartite seating existence observation from
Section 2 (`main.tex`, line 213 & Footnote 1):

1. **Formal definition of $g(n)$ (`allMatchedGivenPref`, `probAllMatched`,
   `probAllMatched_eq_expectation`)**: under uniformly random $\pi \in \Pi_n$, $g(n)$ is the
   probability that nobody is unmatched (which is $0$ for odd $n$, and for even $n$ equals the
   probability that the unique stable matching is perfect when $\pi$ is regular or that $\pi$ is
   irregular, since both stable matchings are perfect in the irregular even case).
2. **Parity-block enumeration of even-spaced regular strings**: for $n = 2m \ge 2$, a regular
   profile is even-spaced if and only if all natural pairs occur at even indices or all occur at
   odd indices; these two classes are disjoint and each has size $3^m - 2$, giving $2 \cdot 3^m - 2$
   profiles in total (including the two irregular profiles).
3. **Theorem 2 (`probAllMatched_odd`, `probAllMatched_even`)**:
   $$g(n) = 0 \quad (n\text{ odd}), \qquad
     g(n) = \frac{3^{n/2} - 1}{2^{n-1}} \quad (n\text{ even}).$$
4. **Asymptotic decay and Figure 2 table (`tendsto_probAllMatched`,
   `probAllMatched_small_values`)**: $\lim_{n \to \infty} g(n) = 0$, $g(n) > 1/2$ for
   $n \in \{2, 4, 6, 8\}$, and exact values for $1 \le n \le 12$.
5. **Even-table seating existence (`exists_seating_perfect_stable_matching`, Section 2, line 213)**:
   given two groups of $m$ people with complete strict preference orders over the opposite group,
   seating a Gale–Shapley bipartite stable matching at alternating even/odd seats around a
   $2m$-person circular table yields a perfect stable conversation matching.

## Main declarations

- `Papers.«arxiv-2411.09716».allMatchedGivenPref`: indicator of whether all people are matched
  given preferences `π`.
- `Papers.«arxiv-2411.09716».probAllMatched`: probability $g(n)$ that every person is matched
  under uniform random preferences $\pi \in \Pi_n$.
- `Papers.«arxiv-2411.09716».probAllMatched_odd`, `Papers.«arxiv-2411.09716».probAllMatched_even`:
  Theorem 2 for odd and even table sizes.
- `Papers.«arxiv-2411.09716».tendsto_probAllMatched`: exponential convergence
  $\lim_{n \to \infty} g(n) = 0$.
- `Papers.«arxiv-2411.09716».probAllMatched_small_values`: exact rational values for
  $1 \le n \le 12$ (Figure 2).
- `Papers.«arxiv-2411.09716».IsBipartiteStable`,
  `Papers.«arxiv-2411.09716».exists_bipartite_stable_matching`,
  `Papers.«arxiv-2411.09716».exists_seating_perfect_stable_matching`,
  `Papers.«arxiv-2411.09716».exists_seating_perfect_stable_matching_of_full_prefs`: Gale–Shapley
  bipartite stability and alternating circular seating existence from Section 2.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- Section 1 (Theorem 2, lines 199–205; Figure 2, lines 155–193):
  `probAllMatched_even`, `tendsto_probAllMatched`, and `probAllMatched_small_values`.
- Section 2 (line 213 & Footnote 1): `IsBipartiteStable`,
  `exists_bipartite_stable_matching`, `exists_seating_perfect_stable_matching`, and
  `exists_seating_perfect_stable_matching_of_full_prefs`.
- Section 6 (lines 366–385): `allMatchedGivenPref`, `probAllMatched`,
  `probAllMatched_odd`, and `probAllMatched_even`.
-/

public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast
open Filter Topology

/-! ### 1. Definition of $g(n)$ (Section 6) -/

section Definition

/-- Indicator of whether every person at an `n`-person table is matched given preferences `π`:
- `0` when `n` is odd;
- `1` when `n` is even and `π` is irregular (both stable matchings are perfect);
- `1` when `n` is even, `π` is regular, and `uniqueStableMatching π hreg` is perfect (`0`
  otherwise). -/
@[expose]
noncomputable def allMatchedGivenPref (n : ℕ) [NeZero n] (π : PrefProfile n) : ℝ :=
  if ¬ Even n then
    0
  else if hreg : IsRegular π then
    if (uniqueStableMatching π hreg).IsPerfect then 1 else 0
  else
    1

/-- Definitional unfolding of `allMatchedGivenPref`. -/
theorem allMatchedGivenPref_def (n : ℕ) [NeZero n] (π : PrefProfile n) :
    allMatchedGivenPref n π =
      if ¬ Even n then
        0
      else if hreg : IsRegular π then
        if (uniqueStableMatching π hreg).IsPerfect then 1 else 0
      else
        1 := rfl

/-- Probability $g(n)$ that every person is matched at a table with `n` people under uniformly
random preferences $\pi \in \Pi_n$. -/
@[expose] noncomputable def probAllMatched (n : ℕ) [NeZero n] : ℝ :=
  (∑ π : PrefProfile n, allMatchedGivenPref n π) / (2 : ℝ) ^ n

/-- Definitional unfolding of `probAllMatched`. -/
theorem probAllMatched_def (n : ℕ) [NeZero n] :
    probAllMatched n = (∑ π : PrefProfile n, allMatchedGivenPref n π) / (2 : ℝ) ^ n := rfl

/-- `probAllMatched n` equals the expectation of `allMatchedGivenPref n` under the uniform
probability weight `(2 : ℝ)⁻¹ ^ n` on each preference profile $\pi \in \Pi_n$. -/
theorem probAllMatched_eq_expectation (n : ℕ) [NeZero n] :
    probAllMatched n =
      ∑ π : PrefProfile n, ((2 : ℝ)⁻¹ ^ n) * allMatchedGivenPref n π := by
  rw [probAllMatched, ← Finset.mul_sum, div_eq_inv_mul, inv_pow]

/-- For every odd table size $n \ge 1$, the probability $g(n)$ that every person is matched is
`0`. -/
theorem probAllMatched_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    probAllMatched n = 0 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  simp [probAllMatched, allMatchedGivenPref, hnot]

end Definition

/-! ### 2. Counting even-spaced regular profiles and Theorem 2 -/

section EvenSpacedCounting

private def evenSeat (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨2 * k.val, by omega⟩

private def oddSeat (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨2 * k.val + 1, by omega⟩

private lemma evenSeat_add_one {m : ℕ} [NeZero (2 * m)] (k : Fin m) :
    evenSeat m k + 1 = oddSeat m k := by
  ext
  have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
  dsimp [evenSeat, oddSeat]
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
    Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 < 2 * m)]

private lemma oddSeat_add_one {m : ℕ} [NeZero (2 * m)] (k : Fin m) :
    oddSeat m k + 1 = evenSeat m ⟨(k.val + 1) % m, Nat.mod_lt _ (by
      have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega)⟩ := by
  ext
  have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
  dsimp [oddSeat, evenSeat]
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  by_cases hk : k.val = m - 1
  · have hsum : 2 * k.val + 1 + 1 = 2 * m := by omega
    rw [hsum, Nat.mod_self, hk, Nat.sub_add_cancel hm, Nat.mod_self, mul_zero]
  · have hlt : 2 * k.val + 1 + 1 < 2 * m := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : k.val + 1 < m)]
    omega

private def noRLPairType : Type :=
  {p : PrefDir × PrefDir // p ≠ (.right, .left)}

private instance : Fintype noRLPairType :=
  Subtype.fintype _

private lemma card_noRLPairType : Fintype.card noRLPairType = 3 := by
  decide

private def equivNoEvenNaturalPair (m : ℕ) [NeZero (2 * m)] :
    {π : PrefProfile (2 * m) // ∀ k : Fin m, ¬ IsNaturalPair π (evenSeat m k)} ≃
      (Fin m → noRLPairType) where
  toFun π k :=
    ⟨(π.1 (evenSeat m k), π.1 (oddSeat m k)), fun h ↦ by
      have hp : IsNaturalPair π.1 (evenSeat m k) := by
        rw [isNaturalPair_iff, evenSeat_add_one]
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact π.2 k hp⟩
  invFun f :=
    ⟨fun i ↦
      if hev : Even i.val then
        (f ⟨i.val / 2, by omega⟩).1.1
      else
        (f ⟨i.val / 2, by omega⟩).1.2,
     fun k hp ↦ by
      rw [isNaturalPair_iff, evenSeat_add_one] at hp
      have h1 : Even (evenSeat m k).val := ⟨k.val, two_mul k.val⟩
      have h2 : ¬ Even (oddSeat m k).val := Nat.not_even_iff_odd.mpr ⟨k.val, rfl⟩
      have hd1 : (evenSeat m k).val / 2 = k.val := Nat.mul_div_right k.val (by omega)
      have hd2 : (oddSeat m k).val / 2 = k.val := by dsimp [oddSeat]; omega
      simp only [h1, h2, ↓reduceDIte, hd1, hd2, Fin.eta] at hp
      exact (f k).2 (Prod.ext hp.1 hp.2)⟩
  left_inv π := by
    ext i
    by_cases hev : Even i.val
    · have hi : evenSeat m ⟨i.val / 2, by omega⟩ = i := by
        ext; dsimp [evenSeat]; obtain ⟨u, hu⟩ := hev; omega
      simp [hev, hi]
    · have hi : oddSeat m ⟨i.val / 2, by omega⟩ = i := by
        ext; dsimp [oddSeat]; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hev; omega
      simp [hev, hi]
  right_inv f := by
    ext k
    · have h1 : Even (evenSeat m k).val := ⟨k.val, two_mul k.val⟩
      have hd1 : (evenSeat m k).val / 2 = k.val := Nat.mul_div_right k.val (by omega)
      simp [h1, hd1]
    · have h2 : ¬ Even (oddSeat m k).val := Nat.not_even_iff_odd.mpr ⟨k.val, rfl⟩
      have hd2 : (oddSeat m k).val / 2 = k.val := by dsimp [oddSeat]; omega
      simp [h2, hd2]

private def equivNoOddNaturalPair (m : ℕ) [NeZero (2 * m)] :
    {π : PrefProfile (2 * m) // ∀ k : Fin m, ¬ IsNaturalPair π (oddSeat m k)} ≃
      (Fin m → noRLPairType) where
  toFun π k :=
    ⟨(π.1 (oddSeat m k), π.1 (oddSeat m k + 1)), fun h ↦ by
      have hp : IsNaturalPair π.1 (oddSeat m k) :=
        ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact π.2 k hp⟩
  invFun f :=
    ⟨fun i ↦
      if hev : Even i.val then
        (f ⟨(i.val + 2 * m - 1) / 2 % m, Nat.mod_lt _ (by
          have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega)⟩).1.2
      else
        (f ⟨i.val / 2, by omega⟩).1.1,
     fun k hp ↦ by
      have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
      rw [isNaturalPair_iff] at hp
      have h1 : ¬ Even (oddSeat m k).val := Nat.not_even_iff_odd.mpr ⟨k.val, rfl⟩
      have hd1 : (oddSeat m k).val / 2 = k.val := by dsimp [oddSeat]; omega
      have hadd := oddSeat_add_one k
      have h2 : Even (oddSeat m k + 1).val := by
        rw [hadd]; exact ⟨_, two_mul _⟩
      have hd2 : ((oddSeat m k + 1).val + 2 * m - 1) / 2 % m = k.val := by
        rw [hadd]
        dsimp [evenSeat]
        by_cases hk : k.val = m - 1
        · rw [hk, Nat.sub_add_cancel hm, Nat.mod_self]
          have hcalc : (2 * 0 + 2 * m - 1) / 2 = m - 1 := by omega
          rw [hcalc, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m)]
          have hcalc : (2 * (k.val + 1) + 2 * m - 1) / 2 = k.val + m := by omega
          rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      simp only [h1, h2, ↓reduceDIte, hd1, hd2, Fin.eta] at hp
      exact (f k).2 (Prod.ext hp.1 hp.2)⟩
  left_inv π := by
    have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
    ext i
    by_cases hev : Even i.val
    · simp only [hev, ↓reduceDIte]
      rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hipos
      · have hi : i = 0 := Fin.ext hi0.symm
        subst hi
        have hcalc : (2 * m - 1) / 2 % m = m - 1 := by
          have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
          rw [hdiv, Nat.mod_eq_of_lt (by omega)]
        have hadd : oddSeat m ⟨m - 1, by omega⟩ + 1 = 0 := by
          rw [oddSeat_add_one]
          ext
          dsimp [evenSeat]
          rw [Nat.sub_add_cancel hm, Nat.mod_self]
        simp only [Fin.val_zero, Nat.zero_add, hcalc]
        rw [hadd]
      · obtain ⟨u, hu⟩ := hev
        have hcalc : (i.val + 2 * m - 1) / 2 % m = u - 1 := by
          have hdiv : (i.val + 2 * m - 1) / 2 = (u - 1) + m := by omega
          rw [hdiv, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hadd : oddSeat m ⟨u - 1, by omega⟩ + 1 = i := by
          rw [oddSeat_add_one]
          ext
          dsimp [evenSeat]
          have hu1 : u - 1 + 1 = u := by omega
          rw [hu1, Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hcalc]
        rw [hadd]
    · have hi : oddSeat m ⟨i.val / 2, by omega⟩ = i := by
        ext; dsimp [oddSeat]; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hev; omega
      simp [hev, hi]
  right_inv f := by
    have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
    ext k
    · have h1 : ¬ Even (oddSeat m k).val := Nat.not_even_iff_odd.mpr ⟨k.val, rfl⟩
      have hd1 : (oddSeat m k).val / 2 = k.val := by dsimp [oddSeat]; omega
      simp [h1, hd1]
    · have hadd := oddSeat_add_one k
      have h2 : Even (oddSeat m k + 1).val := by rw [hadd]; exact ⟨_, two_mul _⟩
      have hd2 : ((oddSeat m k + 1).val + 2 * m - 1) / 2 % m = k.val := by
        rw [hadd]
        dsimp [evenSeat]
        by_cases hk : k.val = m - 1
        · rw [hk, Nat.sub_add_cancel hm, Nat.mod_self]
          have hcalc : (2 * 0 + 2 * m - 1) / 2 = m - 1 := by omega
          rw [hcalc, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m)]
          have hcalc : (2 * (k.val + 1) + 2 * m - 1) / 2 = k.val + m := by omega
          rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      simp [h2, hd2]

private lemma even_mod_two_mul (x m : ℕ) : Even (x % (2 * m)) ↔ Even x := by
  have hdiv := Nat.mod_add_div x (2 * m)
  have hev2 : Even ((2 * m) * (x / (2 * m))) := ⟨m * (x / (2 * m)), by ring⟩
  have h1 : Even (x % (2 * m) + (2 * m) * (x / (2 * m))) ↔
      (Even (x % (2 * m)) ↔ Even ((2 * m) * (x / (2 * m)))) := Nat.even_add
  rw [hdiv] at h1
  exact ⟨fun hm ↦ h1.mpr (iff_of_true hm hev2), fun hx ↦ (h1.mp hx).mpr hev2⟩

private lemma parity_add_even_fin {m : ℕ} [NeZero (2 * m)] (a : Fin (2 * m)) {d : ℕ}
    (hd : Even d) : Even (a + (d : Fin (2 * m))).val ↔ Even a.val := by
  have hval : (a + (d : Fin (2 * m))).val = (a.val + d) % (2 * m) := by
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [hval, even_mod_two_mul, Nat.even_add]
  exact ⟨fun h ↦ h.mpr hd, fun ha ↦ iff_of_true ha hd⟩

private lemma even_step_of_same_parity_fin {m : ℕ} [NeZero (2 * m)] {a b : Fin (2 * m)}
    {d : ℕ} (hb : b = a + (d : Fin (2 * m)))
    (hpar : Even b.val ↔ Even a.val) : Even d := by
  have hval : b.val = (a.val + d) % (2 * m) := by
    rw [hb, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [hval, even_mod_two_mul, Nat.even_add] at hpar
  by_cases ha : Even a.val
  · exact (hpar.mpr ha).mp ha
  · by_contra hd_odd
    exact ha (hpar.mp (iff_of_false ha hd_odd))

private lemma isEvenSpaced_iff_noEven_or_noOdd {m : ℕ} [NeZero (2 * m)] {π : PrefProfile (2 * m)}
    (hreg : IsRegular π) :
    IsEvenSpaced π ↔
      (∀ k : Fin m, ¬ IsNaturalPair π (evenSeat m k)) ∨
      (∀ k : Fin m, ¬ IsNaturalPair π (oddSeat m k)) := by
  have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
  constructor
  · intro hev_sp
    obtain ⟨a₀, ha₀⟩ := isRegular_iff_exists_isNaturalPair.mp hreg
    have hsame : ∀ r : ℕ, ∀ a b : Fin (2 * m), IsNaturalPair π a → IsNaturalPair π b →
        (b - a).val = r → (Even b.val ↔ Even a.val) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro a b ha hb hr
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
        · have hba : b = a := sub_eq_zero.mp (Fin.ext hr)
          rw [hba]
        · let d := nextNaturalPairDist π a
          have hd2 : 2 ≤ d := two_le_nextNaturalPairDist ha
          have hd_le : d ≤ 2 * m := nextNaturalPairDist_le π a
          have hd_even : Even d := by
            have hgap := hev_sp a ha
            rw [naturalPairGap_def] at hgap
            obtain ⟨u, hu⟩ := hgap
            exact ⟨u + 1, by omega⟩
          have hdr : d ≤ r := by
            by_contra hlt
            have hb_eq : b = a + (r : Fin (2 * m)) := by
              rw [← hr, Fin.cast_val_eq_self, add_sub_cancel]
            exact not_isNaturalPair_add_of_lt (by omega) (by omega) (hb_eq ▸ hb)
          let a₁ := a + (d : Fin (2 * m))
          have ha₁ : IsNaturalPair π a₁ := isNaturalPair_add_nextNaturalPairDist ha
          have hpar₁ : Even a₁.val ↔ Even a.val := parity_add_even_fin a hd_even
          have hdiff : (b - a₁).val = r - d := by
            have hsub : b - a₁ = (b - a) - (d : Fin (2 * m)) :=
              sub_add_eq_sub_sub b a (d : Fin (2 * m))
            have hle_fin : (d : Fin (2 * m)) ≤ b - a := by
              rw [Fin.le_def, hr, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
              exact hdr
            rw [hsub, Fin.coe_sub_iff_le.mpr hle_fin, hr, Fin.val_natCast,
              Nat.mod_eq_of_lt (by omega)]
          exact (ih (r - d) (by omega) a₁ b ha₁ hb hdiff).trans hpar₁
    by_cases ha₀_ev : Even a₀.val
    · right
      intro k hk
      have hpar := hsame _ a₀ (oddSeat m k) ha₀ hk rfl
      have hnot : ¬ Even (oddSeat m k).val := Nat.not_even_iff_odd.mpr ⟨k.val, rfl⟩
      exact hnot (hpar.mpr ha₀_ev)
    · left
      intro k hk
      have hpar := hsame _ a₀ (evenSeat m k) ha₀ hk rfl
      have hev : Even (evenSeat m k).val := ⟨k.val, two_mul k.val⟩
      exact ha₀_ev (hpar.mp hev)
  · rintro (hno_ev | hno_odd) a ha
    · have ha_lt : a.val < 2 * m := a.isLt
      have ha_odd : ¬ Even a.val := by
        intro hev
        exact hno_ev ⟨a.val / 2, by omega⟩ (by
          have heq : evenSeat m ⟨a.val / 2, by omega⟩ = a := by
            ext; dsimp [evenSeat]; obtain ⟨u, hu⟩ := hev; omega
          rwa [heq])
      let d := nextNaturalPairDist π a
      have hd2 : 2 ≤ d := two_le_nextNaturalPairDist ha
      let b := a + (d : Fin (2 * m))
      have hb_lt : b.val < 2 * m := b.isLt
      have hb : IsNaturalPair π b := isNaturalPair_add_nextNaturalPairDist ha
      have hb_odd : ¬ Even b.val := by
        intro hev
        exact hno_ev ⟨b.val / 2, by omega⟩ (by
          have heq : evenSeat m ⟨b.val / 2, by omega⟩ = b := by
            ext; dsimp [evenSeat]; obtain ⟨u, hu⟩ := hev; omega
          rwa [heq])
      have hd_even : Even d := even_step_of_same_parity_fin rfl (iff_of_false hb_odd ha_odd)
      rw [naturalPairGap_def]
      obtain ⟨u, hu⟩ := hd_even
      exact ⟨u - 1, by omega⟩
    · have ha_lt : a.val < 2 * m := a.isLt
      have ha_ev : Even a.val := by
        by_contra hodd
        exact hno_odd ⟨a.val / 2, by omega⟩ (by
          have heq : oddSeat m ⟨a.val / 2, by omega⟩ = a := by
            ext; dsimp [oddSeat]; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hodd; omega
          rwa [heq])
      let d := nextNaturalPairDist π a
      have hd2 : 2 ≤ d := two_le_nextNaturalPairDist ha
      let b := a + (d : Fin (2 * m))
      have hb_lt : b.val < 2 * m := b.isLt
      have hb : IsNaturalPair π b := isNaturalPair_add_nextNaturalPairDist ha
      have hb_ev : Even b.val := by
        by_contra hodd
        exact hno_odd ⟨b.val / 2, by omega⟩ (by
          have heq : oddSeat m ⟨b.val / 2, by omega⟩ = b := by
            ext; dsimp [oddSeat]; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hodd; omega
          rwa [heq])
      have hd_even : Even d := even_step_of_same_parity_fin rfl (iff_of_true hb_ev ha_ev)
      rw [naturalPairGap_def]
      obtain ⟨u, hu⟩ := hd_even
      exact ⟨u - 1, by omega⟩

private lemma allMatchedGivenPref_of_even_of_isRegular {n : ℕ} [NeZero n] (heven : Even n)
    {π : PrefProfile n} (hreg : IsRegular π) :
    allMatchedGivenPref n π = if (uniqueStableMatching π hreg).IsPerfect then 1 else 0 := by
  simp [allMatchedGivenPref, heven, hreg]

private lemma allMatchedGivenPref_of_even_of_not_isRegular {n : ℕ} [NeZero n] (heven : Even n)
    {π : PrefProfile n} (hreg : ¬ IsRegular π) :
    allMatchedGivenPref n π = 1 := by
  simp [allMatchedGivenPref, heven, hreg]

private lemma probAllMatched_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    probAllMatched a = probAllMatched b := by
  subst h
  rfl

private theorem probAllMatched_two_mul (m : ℕ) [NeZero (2 * m)] :
    probAllMatched (2 * m) = ((3 : ℝ) ^ m - 1) / (2 : ℝ) ^ (2 * m - 1) := by
  have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
  rw [probAllMatched]
  let S_ev : Finset (PrefProfile (2 * m)) :=
    Finset.univ.filter (fun π ↦ ∀ k : Fin m, ¬ IsNaturalPair π (evenSeat m k))
  let S_odd : Finset (PrefProfile (2 * m)) :=
    Finset.univ.filter (fun π ↦ ∀ k : Fin m, ¬ IsNaturalPair π (oddSeat m k))
  have hcard_ev : S_ev.card = 3 ^ m := by
    rw [← Fintype.card_subtype, Fintype.card_congr (equivNoEvenNaturalPair m),
      Fintype.card_fun, card_noRLPairType, Fintype.card_fin]
  have hcard_odd : S_odd.card = 3 ^ m := by
    rw [← Fintype.card_subtype, Fintype.card_congr (equivNoOddNaturalPair m),
      Fintype.card_fun, card_noRLPairType, Fintype.card_fin]
  let Irr : Finset (PrefProfile (2 * m)) := {fun _ ↦ .right, fun _ ↦ .left}
  have hIrr_eq : Finset.univ.filter (fun π : PrefProfile (2 * m) ↦ IsIrregular π) = Irr := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIrregular_iff, Irr,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.imp (fun hR ↦ funext hR) (fun hL ↦ funext hL),
      fun h ↦ h.imp (fun hR i ↦ by rw [hR]) (fun hL i ↦ by rw [hL])⟩
  have hcard_Irr : Irr.card = 2 := by
    rw [Finset.card_pair]
    intro h
    have : (fun _ : Fin (2 * m) ↦ PrefDir.right) 0 = (fun _ : Fin (2 * m) ↦ PrefDir.left) 0 :=
      congrFun h 0
    cases this
  have hinter : S_ev ∩ S_odd = Irr := by
    ext π
    simp only [S_ev, S_odd, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hIrr_eq, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hev, hodd⟩
      by_contra hnot_irr
      have hreg : IsRegular π := Classical.not_not.mp hnot_irr
      obtain ⟨a, ha⟩ := isRegular_iff_exists_isNaturalPair.mp hreg
      by_cases ha_ev : Even a.val
      · exact hev ⟨a.val / 2, by omega⟩ (by
          have heq : evenSeat m ⟨a.val / 2, by omega⟩ = a := by
            ext; dsimp [evenSeat]; obtain ⟨u, hu⟩ := ha_ev; omega
          rwa [heq])
      · exact hodd ⟨a.val / 2, by omega⟩ (by
          have heq : oddSeat m ⟨a.val / 2, by omega⟩ = a := by
            ext; dsimp [oddSeat]; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp ha_ev; omega
          rwa [heq])
    · intro hirr
      have hno := not_exists_isNaturalPair_of_isIrregular hirr
      exact ⟨fun k hk ↦ hno ⟨_, hk⟩, fun k hk ↦ hno ⟨_, hk⟩⟩
  have hunion : Finset.univ.filter (fun π : PrefProfile (2 * m) ↦
      allMatchedGivenPref (2 * m) π = 1) = S_ev ∪ S_odd := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_ev, S_odd]
    by_cases hreg : IsRegular π
    · simp only [allMatchedGivenPref_of_even_of_isRegular ⟨m, two_mul m⟩ hreg,
        ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not,
        isPerfect_uniqueStableMatching_iff hreg, isEvenSpaced_iff_noEven_or_noOdd hreg]
    · simp only [allMatchedGivenPref_of_even_of_not_isRegular ⟨m, two_mul m⟩ hreg, true_iff]
      have hno := not_exists_isNaturalPair_of_isIrregular hreg
      exact Or.inl fun k hk ↦ hno ⟨_, hk⟩
  have hterm : ∀ π : PrefProfile (2 * m),
      allMatchedGivenPref (2 * m) π = if π ∈ S_ev ∪ S_odd then 1 else 0 := by
    intro π
    have hmem : π ∈ S_ev ∪ S_odd ↔ allMatchedGivenPref (2 * m) π = 1 := by
      rw [← hunion, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    by_cases h1 : allMatchedGivenPref (2 * m) π = 1
    · have hp : π ∈ S_ev ∪ S_odd := hmem.mpr h1
      simp [h1, hp]
    · have hp : π ∉ S_ev ∪ S_odd := fun h ↦ h1 (hmem.mp h)
      by_cases hreg : IsRegular π
      · rw [allMatchedGivenPref_of_even_of_isRegular ⟨m, two_mul m⟩ hreg] at h1 ⊢
        split_ifs with hperf
        · simp [hperf] at h1
        · rfl
      · exact absurd (allMatchedGivenPref_of_even_of_not_isRegular ⟨m, two_mul m⟩ hreg) h1
  have hcard_union : (S_ev ∪ S_odd).card = 2 * 3 ^ m - 2 := by
    have h := Finset.card_union_add_card_inter S_ev S_odd
    rw [hcard_ev, hcard_odd, hinter, hcard_Irr] at h
    omega
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcard_union]
  have hpow3 : 2 ≤ 2 * 3 ^ m := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    omega
  rw [Nat.cast_sub hpow3]
  push_cast
  have hpow2 : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    have h2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ ((2 * m - 1) + 1) := by
      congr 1; omega
    rw [h2, pow_succ']
  rw [hpow2]
  have hne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

/-- **Theorem 2**: for any even table size $n = 2m \ge 2$ (`[NeZero n]`), the
probability $g(n)$ that every person is matched is
$$\frac{3^{n/2} - 1}{2^{n-1}}.$$ -/
theorem probAllMatched_even {n : ℕ} [NeZero n] (heven : Even n) :
    probAllMatched n = ((3 : ℝ) ^ (n / 2) - 1) / (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := heven
  have hne : NeZero (2 * m) := ⟨by have h0 := NeZero.ne (m + m); omega⟩
  rw [probAllMatched_congr (two_mul m).symm, probAllMatched_two_mul m]
  have hdiv : (m + m) / 2 = m := by omega
  have hsub : m + m - 1 = 2 * m - 1 := by omega
  rw [hdiv, hsub]

end EvenSpacedCounting

/-! ### 3. Corollaries: exponential decay and Figure 2 values -/

section Corollaries

/-- As the table size $n \to \infty$, the probability $g(n)$ that every person is matched decays
exponentially to `0`. -/
theorem tendsto_probAllMatched :
    Tendsto (fun n : ℕ ↦ probAllMatched (n + 1)) atTop (nhds 0) := by
  have h_upper : Tendsto (fun n : ℕ ↦ 2 * (3 / 4 : ℝ) ^ ((n + 1) / 2)) atTop (nhds 0) := by
    have hgeom : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun n hn ↦ by omega⟩
    simpa using (hgeom.comp hdiv).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h_upper (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases Nat.even_or_odd (n + 1) with hev | hodd
    · rw [probAllMatched_even hev]
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((n + 1) / 2) := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1 - 1) := by positivity
      exact div_nonneg (by linarith) h2.le
    · rw [probAllMatched_odd hodd]
  · rcases Nat.even_or_odd (n + 1) with hev | hodd
    · rw [probAllMatched_even hev]
      obtain ⟨m, hm⟩ := hev
      have hm1 : 1 ≤ m := by omega
      have hdiv : (n + 1) / 2 = m := by omega
      have hsub : n + 1 - 1 = 2 * m - 1 := by omega
      rw [hdiv, hsub]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) := by positivity
      rw [div_le_iff₀ hpos]
      have hpow4 : (4 : ℝ) ^ m = 2 * (2 : ℝ) ^ (2 * m - 1) := by
        have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ ((2 * m - 1) + 1) := by
          rw [show (2 * m - 1) + 1 = 2 * m by omega, pow_mul]
          norm_num
        rw [h4, pow_succ']
      have h34 : (3 / 4 : ℝ) ^ m * (4 : ℝ) ^ m = (3 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      calc (3 : ℝ) ^ m - 1 ≤ (3 : ℝ) ^ m := by linarith
        _ = (3 / 4 : ℝ) ^ m * (4 : ℝ) ^ m := h34.symm
        _ = 2 * (3 / 4 : ℝ) ^ m * (2 : ℝ) ^ (2 * m - 1) := by rw [hpow4]; ring
    · rw [probAllMatched_odd hodd]
      positivity

/-- Exact rational values of $g(n)$ for small tables $n = 2, 4, 6, 8, 10, 12$ (Figure 2),
confirming $g(n) > 1/2$ for $n \in \{2, 4, 6, 8\}$. -/
theorem probAllMatched_small_values :
    probAllMatched 2 = 1 ∧
    probAllMatched 4 = 1 ∧
    probAllMatched 6 = 13 / 16 ∧
    probAllMatched 8 = 5 / 8 ∧
    probAllMatched 10 = 121 / 256 ∧
    probAllMatched 12 = 91 / 256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probAllMatched_even even_two]; norm_num
  · rw [probAllMatched_even (by decide : Even 4)]; norm_num
  · rw [probAllMatched_even (by decide : Even 6)]; norm_num
  · rw [probAllMatched_even (by decide : Even 8)]; norm_num
  · rw [probAllMatched_even (by decide : Even 10)]; norm_num
  · rw [probAllMatched_even (by decide : Even 12)]; norm_num

end Corollaries

/-! ### 4. Bipartite seating existence for even tables (Section 2, line 213) -/

section BipartiteSeating

/-- Bipartite stability of a bijection `M : Fin m ≃ Fin m` between two groups of size `m` equipped
with strict preference orders `prefA` and `prefB` over the opposite group: no pair `(u, v)`
mutually strictly prefers each other over their assigned partners `M u` and `M.symm v`. -/
@[expose] def IsBipartiteStable {m : ℕ} (prefA : Fin m → LinearOrder (Fin m))
    (prefB : Fin m → LinearOrder (Fin m)) (M : Fin m ≃ Fin m) : Prop :=
  ∀ u v : Fin m, ¬ ((prefA u).lt v (M u) ∧ (prefB v).lt u (M.symm v))

/-- Definitional unfolding of `IsBipartiteStable`. -/
theorem isBipartiteStable_def {m : ℕ} (prefA : Fin m → LinearOrder (Fin m))
    (prefB : Fin m → LinearOrder (Fin m)) (M : Fin m ≃ Fin m) :
    IsBipartiteStable prefA prefB M =
      ∀ u v : Fin m, ¬ ((prefA u).lt v (M u) ∧ (prefB v).lt u (M.symm v)) := rfl

/-- Equivalence characterization of `IsBipartiteStable`. -/
theorem isBipartiteStable_iff {m : ℕ} {prefA : Fin m → LinearOrder (Fin m)}
    {prefB : Fin m → LinearOrder (Fin m)} {M : Fin m ≃ Fin m} :
    IsBipartiteStable prefA prefB M ↔
      ∀ u v : Fin m, ¬ ((prefA u).lt v (M u) ∧ (prefB v).lt u (M.symm v)) := Iff.rfl

private noncomputable abbrev prefOrderIso {m : ℕ} (lo : LinearOrder (Fin m)) :
    @OrderIso (Fin m) (Fin m) inferInstance lo.toLE :=
  @Fintype.orderIsoFinOfCardEq (Fin m) lo _ m (Fintype.card_fin m)

/-- **Gale–Shapley existence theorem** for two groups of size `m`: given complete strict
preference orders `prefA` and `prefB`, there exists a bipartite stable bijection
`M : Fin m ≃ Fin m`. -/
theorem exists_bipartite_stable_matching {m : ℕ} (prefA : Fin m → LinearOrder (Fin m))
    (prefB : Fin m → LinearOrder (Fin m)) :
    ∃ M : Fin m ≃ Fin m, IsBipartiteStable prefA prefB M := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Equiv.refl (Fin 0), fun u ↦ Fin.elim0 u⟩
  · let Valid (cnt : Fin m → ℕ) (held : Fin m → Option (Fin m)) : Prop :=
      (∀ u, cnt u ≤ m) ∧
      (∀ v u, held v = some u →
        ∃ (hc1 : 1 ≤ cnt u) (hlt : cnt u - 1 < m), prefOrderIso (prefA u) ⟨cnt u - 1, hlt⟩ = v) ∧
      (∀ u (k : Fin m), k.val < cnt u →
        ∃ u', held (prefOrderIso (prefA u) k) = some u' ∧
          (u' = u ∨ (prefB (prefOrderIso (prefA u) k)).lt u' u))
    have hvalid0 : Valid (fun _ ↦ 0) (fun _ ↦ none) :=
      ⟨fun _ ↦ Nat.zero_le m, fun _ u (h : none = some u) ↦ absurd h.symm (Option.some_ne_none u),
        fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    have hstep : ∀ cnt : Fin m → ℕ, ∀ held : Fin m → Option (Fin m), Valid cnt held →
        (∃ M : Fin m ≃ Fin m, IsBipartiteStable prefA prefB M) ∨
        ∃ (cnt' : Fin m → ℕ) (held' : Fin m → Option (Fin m)),
          Valid cnt' held' ∧ ∑ u, cnt u < ∑ u, cnt' u := by
      intro cnt held ⟨hbound, hheld, hinv⟩
      by_cases hall : ∀ u : Fin m, ∃ v : Fin m, held v = some u
      · left
        choose M hM_held using hall
        have hM_inj : Function.Injective M := by
          intro u₁ u₂ heq
          have h1 := hM_held u₁
          rw [heq, hM_held u₂] at h1
          exact Option.some.inj h1.symm
        let eM : Fin m ≃ Fin m := Equiv.ofBijective M
          ((Fintype.bijective_iff_injective_and_card M).mpr ⟨hM_inj, rfl⟩)
        refine ⟨eM, fun u v ⟨hA, hB⟩ ↦ ?_⟩
        let eA : Fin m ≃ Fin m := (prefOrderIso (prefA u)).toEquiv
        let k_v : Fin m := eA.symm v
        have hk_v : prefOrderIso (prefA u) k_v = v := eA.apply_symm_apply v
        obtain ⟨hc1, hlt_sub, hk_Mu_spec⟩ := hheld (M u) u (hM_held u)
        let k_Mu : Fin m := eA.symm (M u)
        have hk_Mu : prefOrderIso (prefA u) k_Mu = M u := eA.apply_symm_apply (M u)
        have hk_Mu_eq : k_Mu.val = cnt u - 1 := by
          have := eA.injective (hk_Mu.trans hk_Mu_spec.symm)
          exact congrArg Fin.val this
        have hlt_k : k_v < k_Mu :=
          (@OrderIso.lt_iff_lt _ _ _ (prefA u).toPreorder
            (prefOrderIso (prefA u)) k_v k_Mu).mp (by rw [hk_v, hk_Mu]; exact hA)
        have hlt_cnt : k_v.val < cnt u := by omega
        obtain ⟨u', hu'_held, hu'_le⟩ := hinv u k_v hlt_cnt
        rw [hk_v] at hu'_held hu'_le
        have hu'_eq : u' = eM.symm v := by
          have h1 : held (eM (eM.symm v)) = some (eM.symm v) := hM_held (eM.symm v)
          rw [Equiv.apply_symm_apply, hu'_held] at h1
          exact Option.some.inj h1
        rw [hu'_eq] at hu'_le
        rcases hu'_le with h_eq | hltB
        · rw [h_eq] at hB
          exact (((prefB v).lt_iff_le_not_ge _ _).mp hB).2 ((prefB v).le_refl _)
        · exact (((prefB v).lt_iff_le_not_ge _ _).mp hB).2
            (((prefB v).lt_iff_le_not_ge _ _).mp hltB).1
      · right
        push Not at hall
        obtain ⟨u₀, hu₀_unheld⟩ := hall
        have hu₀_lt : cnt u₀ < m := by
          by_contra hge
          have heq_m : cnt u₀ = m := Nat.le_antisymm (hbound u₀) (by omega)
          have hall_v : ∀ v : Fin m, (held v).isSome := by
            intro v
            let eA₀ : Fin m ≃ Fin m := (prefOrderIso (prefA u₀)).toEquiv
            let k : Fin m := eA₀.symm v
            have hk : prefOrderIso (prefA u₀) k = v := eA₀.apply_symm_apply v
            obtain ⟨u', hu', _⟩ := hinv u₀ k (by omega)
            rw [hk] at hu'
            simp [hu']
          choose g hg using fun v ↦ Option.isSome_iff_exists.mp (hall_v v)
          have hg_inj : Function.Injective g := by
            intro v₁ v₂ heq
            obtain ⟨_, w₁, hs1⟩ := hheld v₁ (g v₁) (hg v₁)
            obtain ⟨_, w₂, hs2⟩ := hheld v₂ (g v₂) (hg v₂)
            have hcnt_eq : cnt (g v₁) = cnt (g v₂) := congrArg cnt heq
            have hidx : (⟨cnt (g v₁) - 1, w₁⟩ : Fin m) = ⟨cnt (g v₂) - 1, w₂⟩ := by
              ext
              dsimp only
              omega
            rw [← hs1, ← hs2, hidx, heq]
          have hg_surj : Function.Surjective g :=
            ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩).2
          obtain ⟨v₀, hv₀⟩ := hg_surj u₀
          exact hu₀_unheld v₀ (hv₀ ▸ hg v₀)
        let v₀ := prefOrderIso (prefA u₀) ⟨cnt u₀, hu₀_lt⟩
        let cnt' : Fin m → ℕ := Function.update cnt u₀ (cnt u₀ + 1)
        let accept : Bool :=
          match held v₀ with
          | none => true
          | some u₁ => decide ((prefB v₀).lt u₀ u₁)
        let held' : Fin m → Option (Fin m) :=
          if accept then Function.update held v₀ (some u₀) else held
        refine ⟨cnt', held', ⟨?_, ?_, ?_⟩, ?_⟩
        · intro u
          dsimp [cnt']
          rw [Function.update_apply]
          split_ifs with hu
          · subst hu; omega
          · exact hbound u
        · intro v u hv
          dsimp [held', cnt'] at hv ⊢
          split_ifs at hv with hacc
          · rw [Function.update_apply] at hv
            split_ifs at hv with hvv₀
            · subst hvv₀
              have hu_eq : u = u₀ := (Option.some.inj hv).symm
              subst hu_eq
              simp only [Function.update_self]
              refine ⟨by omega, by omega, ?_⟩
              dsimp [v₀]
            · obtain ⟨hc1, hlt_sub, hkc⟩ := hheld v u hv
              have hne_u : u ≠ u₀ := fun h ↦ hu₀_unheld v (h ▸ hv)
              simp only [Function.update_of_ne hne_u]
              exact ⟨hc1, hlt_sub, hkc⟩
          · obtain ⟨hc1, hlt_sub, hkc⟩ := hheld v u hv
            have hne_u : u ≠ u₀ := fun h ↦ hu₀_unheld v (h ▸ hv)
            simp only [Function.update_of_ne hne_u]
            exact ⟨hc1, hlt_sub, hkc⟩
        · intro u k hk
          dsimp [cnt', held'] at hk ⊢
          rw [Function.update_apply] at hk
          split_ifs at hk with hu
          · subst hu
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · obtain ⟨u', hu', hle⟩ := hinv u k hlt
              let v := prefOrderIso (prefA u) k
              change ∃ w, (if accept then Function.update held v₀ (some u) else held) v = some w ∧
                (w = u ∨ (prefB v).lt w u)
              split_ifs with hacc
              · rw [Function.update_apply]
                split_ifs with hvv₀
                · rw [hvv₀]
                  exact ⟨u, rfl, Or.inl rfl⟩
                · exact ⟨u', hu', hle⟩
              · exact ⟨u', hu', hle⟩
            · have hv_eq : prefOrderIso (prefA u) k = v₀ := by
                dsimp [v₀]
                congr 1
                exact Fin.ext heq
              rw [hv_eq]
              by_cases hnone : held v₀ = none
              · simp [accept, hnone, Function.update_self]
              · obtain ⟨u₁, hcur⟩ := Option.ne_none_iff_exists'.mp hnone
                by_cases hltB : (prefB v₀).lt u u₁
                · simp [accept, hcur, hltB, Function.update_self]
                · have hnot_acc :
                      (if accept then Function.update held v₀ (some u) else held) v₀ =
                        some u₁ := by
                    simp [accept, hcur, hltB]
                  rw [hnot_acc]
                  have hltB' : (prefB v₀).lt u₁ u := by
                    rcases (prefB v₀).le_total u₁ u with hle1 | hle2
                    · refine ((prefB v₀).lt_iff_le_not_ge _ _).mpr ⟨hle1, fun hge ↦ ?_⟩
                      have heq_u : u₁ = u := (prefB v₀).le_antisymm u₁ u hle1 hge
                      exact hu₀_unheld v₀ (heq_u ▸ hcur)
                    · exfalso
                      apply hltB
                      refine ((prefB v₀).lt_iff_le_not_ge _ _).mpr ⟨hle2, fun hge ↦ ?_⟩
                      have heq_u : u₁ = u := (prefB v₀).le_antisymm u₁ u hge hle2
                      exact hu₀_unheld v₀ (heq_u ▸ hcur)
                  exact ⟨u₁, rfl, Or.inr hltB'⟩
          · obtain ⟨u', hu', hle⟩ := hinv u k hk
            let v := prefOrderIso (prefA u) k
            change ∃ w, (if accept then Function.update held v₀ (some u₀) else held) v = some w ∧
              (w = u ∨ (prefB v).lt w u)
            split_ifs with hacc
            · rw [Function.update_apply]
              split_ifs with hvv₀
              · change held v = some u' at hu'
                rw [hvv₀] at hu'
                dsimp [accept] at hacc
                rw [hu'] at hacc
                simp only [decide_eq_true_eq] at hacc
                have hacc' : (prefB v).lt u₀ u' := by
                  rw [hvv₀]
                  exact hacc
                refine ⟨u₀, rfl, Or.inr ?_⟩
                rcases hle with rfl | hlt'
                · exact hacc'
                · have h1 := ((prefB v).lt_iff_le_not_ge _ _).mp hacc'
                  have h2 := ((prefB v).lt_iff_le_not_ge _ _).mp hlt'
                  exact ((prefB v).lt_iff_le_not_ge _ _).mpr
                    ⟨(prefB v).le_trans _ _ _ h1.1 h2.1,
                      fun hge ↦ h2.2 ((prefB v).le_trans _ _ _ hge h1.1)⟩
              · exact ⟨u', hu', hle⟩
            · exact ⟨u', hu', hle⟩
        · dsimp [cnt']
          have hsum1 := Finset.sum_update_of_mem (Finset.mem_univ u₀) cnt (cnt u₀ + 1)
          have hsum2 := Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ u₀)
          rw [Finset.sdiff_singleton_eq_erase] at hsum1
          omega
    have hrec : ∀ rem : ℕ, ∀ cnt : Fin m → ℕ, ∀ held : Fin m → Option (Fin m),
        Valid cnt held → m * m - ∑ u, cnt u ≤ rem →
        ∃ M : Fin m ≃ Fin m, IsBipartiteStable prefA prefB M := by
      intro rem
      induction rem with
      | zero =>
        intro cnt held hv hrem
        rcases hstep cnt held hv with hM | ⟨cnt', held', hv', hlt⟩
        · exact hM
        · have hbound_sum : ∑ u : Fin m, cnt' u ≤ m * m := by
            calc ∑ u : Fin m, cnt' u ≤ ∑ _ : Fin m, m := Finset.sum_le_sum fun u _ ↦ hv'.1 u
              _ = m * m := by simp
          omega
      | succ rem ih =>
        intro cnt held hv hrem
        rcases hstep cnt held hv with hM | ⟨cnt', held', hv', hlt⟩
        · exact hM
        · exact ih cnt' held' hv' (by omega)
    exact hrec (m * m) (fun _ ↦ 0) (fun _ ↦ none) hvalid0 (by simp)

/-- **Even-table seating existence (Section 2, line 213 & Footnote 1)**: given two groups
of `m` people (`1 ≤ m`) with complete strict preference orders `prefA` and `prefB` over the
opposite group, there exists a seating around a `2 * m`-person circular table (placing group A at
even seats and group B at odd seats) and a preference profile `π : PrefProfile (2 * m)` induced by
their rankings over their seated neighbors that admits a perfect stable matching. -/
theorem exists_seating_perfect_stable_matching {m : ℕ} [NeZero (2 * m)]
    (prefA : Fin m → LinearOrder (Fin m)) (prefB : Fin m → LinearOrder (Fin m)) :
    ∃ (seatA : Fin m ↪ Fin (2 * m)) (seatB : Fin m ↪ Fin (2 * m))
      (π : PrefProfile (2 * m)) (μ : TableMatching (2 * m)),
      Disjoint (Finset.univ.map seatA) (Finset.univ.map seatB) ∧
      (∀ u : Fin m, ∃ vL vR : Fin m,
        seatA u - 1 = seatB vL ∧ seatA u + 1 = seatB vR ∧
        (π (seatA u) = .right ↔ (prefA u).lt vR vL)) ∧
      (∀ v : Fin m, ∃ uL uR : Fin m,
        seatB v - 1 = seatA uL ∧ seatB v + 1 = seatA uR ∧
        (π (seatB v) = .left ↔ (prefB v).lt uL uR)) ∧
      μ.IsPerfect ∧ IsStable π μ := by
  classical
  have hm : 1 ≤ m := by have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m); omega
  obtain ⟨M, hM⟩ := exists_bipartite_stable_matching prefA prefB
  let seatA : Fin m ↪ Fin (2 * m) :=
    ⟨evenSeat m, fun k₁ k₂ h ↦ by
      have hv : (evenSeat m k₁).val = (evenSeat m k₂).val := congrArg Fin.val h
      dsimp [evenSeat] at hv
      exact Fin.ext (by omega)⟩
  let seatB : Fin m ↪ Fin (2 * m) :=
    ⟨fun v ↦ oddSeat m (M.symm v), fun v₁ v₂ h ↦ by
      have hv : (oddSeat m (M.symm v₁)).val = (oddSeat m (M.symm v₂)).val := congrArg Fin.val h
      dsimp [oddSeat] at hv
      exact M.symm.injective (Fin.ext (by omega))⟩
  have hseatA : ∀ u, seatA u = evenSeat m u := fun _ ↦ rfl
  have hseatB : ∀ v, seatB v = oddSeat m (M.symm v) := fun _ ↦ rfl
  let π : PrefProfile (2 * m) := fun i ↦
    if hev : Even i.val then
      let u : Fin m := ⟨i.val / 2, by omega⟩
      let v_left : Fin m := M ⟨(u.val + m - 1) % m, Nat.mod_lt _ hm⟩
      if (prefA u).lt (M u) v_left then .right else .left
    else
      let k : Fin m := ⟨i.val / 2, by omega⟩
      let v : Fin m := M k
      let u_right : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
      if (prefB v).lt k u_right then .left else .right
  refine ⟨seatA, seatB, π, evenParityMatching m, ?_, ?_, ?_, evenParityMatching_isPerfect m, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_map] at hxA hxB
    rcases hxA with ⟨k₁, _, rfl⟩
    rcases hxB with ⟨k₂, _, h⟩
    have hv : (evenSeat m k₁).val = (oddSeat m (M.symm k₂)).val := congrArg Fin.val h.symm
    dsimp [evenSeat, oddSeat] at hv
    omega
  · intro u
    let uPrev : Fin m := ⟨(u.val + m - 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨M uPrev, M u, ?_, ?_, ?_⟩
    · rw [sub_eq_iff_eq_add, hseatA, hseatB, Equiv.symm_apply_apply, oddSeat_add_one uPrev]
      congr 1
      ext
      dsimp [uPrev]
      by_cases hu0 : u.val = 0
      · rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          Nat.sub_add_cancel hm, Nat.mod_self]
      · have hcalc : u.val + m - 1 = (u.val - 1) + m := by omega
        rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.val - 1 < m),
          Nat.sub_add_cancel (by omega : 1 ≤ u.val), Nat.mod_eq_of_lt u.isLt]
    · rw [hseatA, hseatB, Equiv.symm_apply_apply, evenSeat_add_one u]
    · have hev : Even (evenSeat m u).val := ⟨u.val, two_mul u.val⟩
      have hdiv : (evenSeat m u).val / 2 = u.val := Nat.mul_div_right u.val (by omega)
      have hidx : (⟨(evenSeat m u).val / 2, by omega⟩ : Fin m) = u := by ext; simp [hdiv]
      simp only [hseatA, π, hdiv, Fin.eta]
      split_ifs with hlt
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        convert hlt
        exact hdiv.symm
      · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ hlt ?_⟩
        convert h
  · intro v
    let k : Fin m := M.symm v
    let uNext : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨k, uNext, ?_, ?_, ?_⟩
    · rw [sub_eq_iff_eq_add, hseatA, hseatB, evenSeat_add_one k]
    · rw [hseatA, hseatB, oddSeat_add_one k]
    · have hnot_ev : ¬ Even (oddSeat m (M.symm v)).val :=
        Nat.not_even_iff_odd.mpr ⟨(M.symm v).val, rfl⟩
      have hdiv : (oddSeat m (M.symm v)).val / 2 = (M.symm v).val := by
        dsimp [oddSeat]; omega
      have hidx : M ⟨(oddSeat m (M.symm v)).val / 2, by omega⟩ = v := by
        have hk_eq : (⟨(oddSeat m (M.symm v)).val / 2, by omega⟩ : Fin m) = k := by
          ext; simp [k, hdiv]
        rw [hk_eq]
        exact M.apply_symm_apply v
      simp only [hseatB, π, hdiv, Fin.eta, Equiv.apply_symm_apply]
      split_ifs with hlt
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        convert hlt
        exact hidx.symm
      · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ hlt ?_⟩
        convert h
  · rw [isStable_iff_forall_not_isBlockingPair]
    intro i hbp
    rw [isBlockingPair_iff_of_two_le (by omega)] at hbp
    rcases hbp with ⟨hne, hunm1 | hR, hunm2 | hL⟩
    · exact evenParityMatching_isPerfect m i hunm1
    · exact evenParityMatching_isPerfect m i hunm1
    · exact evenParityMatching_isPerfect m (i + 1) hunm2
    · by_cases hev : Even i.val
      · have hpair : evenParityMatching m i = i + 1 := by
          rw [evenParityMatching_apply]
          simp [hev]
        exact hne hpair
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
        have hi_eq : i = oddSeat m ⟨k, by omega⟩ := by ext; dsimp [oddSeat]; omega
        let kFin : Fin m := ⟨k, by omega⟩
        let kNext : Fin m := ⟨(k + 1) % m, Nat.mod_lt _ hm⟩
        have hi1_eq : i + 1 = evenSeat m kNext := by
          rw [hi_eq]; exact oddSeat_add_one kFin
        have hnot_ev_i : ¬ Even i.val := hev
        have hdiv_i : i.val / 2 = k := by omega
        simp only [π, hnot_ev_i, ↓reduceDIte] at hR
        split_ifs at hR with hltB
        have hev_i1 : Even (i + 1).val := by
          rw [hi1_eq]; exact ⟨kNext.val, two_mul kNext.val⟩
        have hdiv_i1 : (i + 1).val / 2 = kNext.val := by
          rw [hi1_eq]; dsimp [evenSeat]; exact Nat.mul_div_right kNext.val (by omega)
        simp only [π, hev_i1, ↓reduceDIte] at hL
        split_ifs at hL with hltA
        have hkFin_eq : (⟨i.val / 2, by omega⟩ : Fin m) = kFin := Fin.ext hdiv_i
        have hkNext_eq : (⟨(i + 1).val / 2, by omega⟩ : Fin m) = kNext := Fin.ext hdiv_i1
        have hsucc_eq : (⟨(i.val / 2 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = kNext := by
          ext; simp [kNext, hdiv_i]
        have hprev_eq : (⟨((i + 1).val / 2 + m - 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = kFin := by
          ext
          dsimp [kFin]
          rw [hdiv_i1]
          dsimp [kNext]
          by_cases hkm : k = m - 1
          · rw [hkm, Nat.sub_add_cancel hm, Nat.mod_self, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)]
            have hcalc : k + 1 + m - 1 = k + m := by omega
            rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hB_eq :
            (prefB (M kFin)).lt kFin kNext ↔
              (prefB (M ⟨i.val / 2, by omega⟩)).lt
                ⟨i.val / 2, by omega⟩ ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ hm⟩ := by
          rw [hkFin_eq, hsucc_eq]
        have hA_eq :
            (prefA kNext).lt (M kNext) (M kFin) ↔
              (prefA ⟨(i + 1).val / 2, by omega⟩).lt
                (M ⟨(i + 1).val / 2, by omega⟩)
                (M ⟨((i + 1).val / 2 + m - 1) % m, Nat.mod_lt _ hm⟩) := by
          rw [hkNext_eq, hprev_eq]
        have hltB₁ : ¬ (prefB (M kFin)).lt kFin kNext := fun h ↦ hltB (hB_eq.mp h)
        have hltA₁ : ¬ (prefA kNext).lt (M kNext) (M kFin) := fun h ↦ hltA (hA_eq.mp h)
        have hne_k : kNext ≠ kFin := by
          intro heq_k
          have hmod_k : (k + 1) % m = k := congrArg Fin.val heq_k
          have hm1 : m = 1 := by
            rcases eq_or_lt_of_le hm with rfl | hm2
            · rfl
            · by_cases hkm : k = m - 1
              · rw [hkm, Nat.sub_add_cancel hm, Nat.mod_self] at hmod_k
                omega
              · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)] at hmod_k
                omega
          subst hm1
          have hsub_add : i - 1 = i + 1 := by
            ext
            have hi_lt : i.val < 2 * 1 := i.isLt
            rw [Fin.val_sub, Fin.val_add, Fin.val_one']
            omega
          have hpair : evenParityMatching 1 i = i + 1 := by
            rw [evenParityMatching_apply]
            simp [hev, hsub_add]
          exact hne hpair
        have hltA' : (prefA kNext).lt (M kFin) (M kNext) := by
          let _ := prefA kNext
          rcases lt_trichotomy (M kFin) (M kNext) with h1 | heq | h2
          · exact h1
          · exact absurd (M.injective heq).symm hne_k
          · exact absurd h2 hltA₁
        have hltB' : (prefB (M kFin)).lt kNext kFin := by
          let _ := prefB (M kFin)
          rcases lt_trichotomy kNext kFin with h1 | heq | h2
          · exact h1
          · exact absurd heq hne_k
          · exact absurd h2 hltB₁
        exact hM kNext (M kFin) ⟨hltA', by simpa using hltB'⟩

/-- **Even-table seating existence from full preference lists (Section 2, line 213 &
Footnote 1)**: given `2 * m` people (`1 ≤ m`), each holding a complete strict preference list over
all `2 * m - 1` other people, there exists a circular seating `seating : Fin (2 * m) ≃ Fin (2 * m)`
(mapping each seat `i` to the person seated there) and a neighbor preference profile
`π : PrefProfile (2 * m)` compatible with every person's full preference list over their seated
neighbors that admits a perfect stable matching. -/
theorem exists_seating_perfect_stable_matching_of_full_prefs {m : ℕ} [NeZero (2 * m)]
    (pref : ∀ p : Fin (2 * m), LinearOrder {q : Fin (2 * m) // q ≠ p}) :
    ∃ (seating : Fin (2 * m) ≃ Fin (2 * m))
      (π : PrefProfile (2 * m)) (μ : TableMatching (2 * m)),
      (∀ i : Fin (2 * m),
        ∀ (hL : seating (i - 1) ≠ seating i) (hR : seating (i + 1) ≠ seating i),
          ((pref (seating i)).lt ⟨seating (i + 1), hR⟩ ⟨seating (i - 1), hL⟩ → π i = .right) ∧
          ((pref (seating i)).lt ⟨seating (i - 1), hL⟩ ⟨seating (i + 1), hR⟩ → π i = .left)) ∧
      μ.IsPerfect ∧ IsStable π μ := by
  classical
  let grpA : Fin m → Fin (2 * m) := fun u ↦ ⟨u.val, by omega⟩
  let grpB : Fin m → Fin (2 * m) := fun v ↦ ⟨m + v.val, by omega⟩
  have hgrpA_inj : Function.Injective grpA := fun _ _ h ↦
    Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)
  have hgrpB_inj : Function.Injective grpB := fun _ _ h ↦ Fin.ext (by
    have hv := congrArg (Fin.val : Fin (2 * m) → ℕ) h
    dsimp [grpB] at hv
    omega)
  have hAB : ∀ u v : Fin m, grpA u ≠ grpB v := fun u v h ↦ by
    have hv := congrArg (Fin.val : Fin (2 * m) → ℕ) h
    dsimp [grpA, grpB] at hv
    omega
  let prefA : Fin m → LinearOrder (Fin m) := fun u ↦
    @LinearOrder.lift' (Fin m) {q : Fin (2 * m) // q ≠ grpA u} (pref (grpA u))
      (fun v ↦ ⟨grpB v, (hAB u v).symm⟩)
      (fun _ _ h ↦ hgrpB_inj (congrArg Subtype.val h))
  let prefB : Fin m → LinearOrder (Fin m) := fun v ↦
    @LinearOrder.lift' (Fin m) {q : Fin (2 * m) // q ≠ grpB v} (pref (grpB v))
      (fun u ↦ ⟨grpA u, hAB u v⟩)
      (fun _ _ h ↦ hgrpA_inj (congrArg Subtype.val h))
  obtain ⟨seatA, seatB, π, μ, hdisj, hA, hB, hperf, hstab⟩ :=
    exists_seating_perfect_stable_matching prefA prefB
  let place : Fin (2 * m) → Fin (2 * m) := fun p ↦
    if hp : p.val < m then seatA ⟨p.val, hp⟩ else seatB ⟨p.val - m, by omega⟩
  have hplace_A : ∀ u : Fin m, place (grpA u) = seatA u := fun u ↦ by
    dsimp [place, grpA]
    simp [u.isLt]
  have hplace_B : ∀ v : Fin m, place (grpB v) = seatB v := fun v ↦ by
    dsimp [place, grpB]
    have hnot : ¬ m + v.val < m := by omega
    simp [hnot]
  have hplace_inj : Function.Injective place := by
    intro p₁ p₂ h
    by_cases h₁ : p₁.val < m <;> by_cases h₂ : p₂.val < m
    · dsimp [place] at h
      simp only [h₁, h₂, ↓reduceDIte] at h
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (seatA.injective h))
    · dsimp [place] at h
      simp only [h₁, h₂, ↓reduceDIte] at h
      exact absurd (Finset.mem_map_of_mem seatB (Finset.mem_univ _))
        (Finset.disjoint_left.mp hdisj (h ▸ Finset.mem_map_of_mem seatA (Finset.mem_univ _)))
    · dsimp [place] at h
      simp only [h₁, h₂, ↓reduceDIte] at h
      exact absurd (Finset.mem_map_of_mem seatA (Finset.mem_univ _))
        (Finset.disjoint_right.mp hdisj (h.symm ▸ Finset.mem_map_of_mem seatB (Finset.mem_univ _)))
    · dsimp [place] at h
      simp only [h₁, h₂, ↓reduceDIte] at h
      have hv := congrArg (Fin.val : Fin m → ℕ) (seatB.injective h)
      dsimp at hv
      exact Fin.ext (by omega)
  let placeEquiv : Fin (2 * m) ≃ Fin (2 * m) :=
    Equiv.ofBijective place ((Fintype.bijective_iff_injective_and_card place).mpr ⟨hplace_inj, rfl⟩)
  let seating : Fin (2 * m) ≃ Fin (2 * m) := placeEquiv.symm
  have hseat_A : ∀ u : Fin m, seating (seatA u) = grpA u := fun u ↦ by
    rw [← hplace_A u]
    exact placeEquiv.symm_apply_apply (grpA u)
  have hseat_B : ∀ v : Fin m, seating (seatB v) = grpB v := fun v ↦ by
    rw [← hplace_B v]
    exact placeEquiv.symm_apply_apply (grpB v)
  have congr_pref : ∀ {p₁ p₂ q₁ q₁' q₂ q₂' : Fin (2 * m)}
      (hp : p₁ = p₂) (hq₁ : q₁ = q₁') (hq₂ : q₂ = q₂')
      (h1 : q₁ ≠ p₁) (h1' : q₁' ≠ p₂) (h2 : q₂ ≠ p₁) (h2' : q₂' ≠ p₂),
      (pref p₁).lt ⟨q₁, h1⟩ ⟨q₂, h2⟩ ↔ (pref p₂).lt ⟨q₁', h1'⟩ ⟨q₂', h2'⟩ := by
    rintro p _ q _ r _ rfl rfl rfl _ _ _ _
    rfl
  refine ⟨seating, π, μ, ?_, hperf, hstab⟩
  intro i hL hR
  have hi_place : place (seating i) = i := placeEquiv.apply_symm_apply i
  by_cases hp : (seating i).val < m
  · let u : Fin m := ⟨(seating i).val, hp⟩
    have hu_grp : grpA u = seating i := Fin.ext rfl
    have hi_seat : i = seatA u := by
      rw [← hi_place, ← hu_grp, hplace_A]
    obtain ⟨vL, vR, hL_eq, hR_eq, hpi⟩ := hA u
    have hsiL : seating (i - 1) = grpB vL := by
      rw [← hi_seat] at hL_eq
      rw [hL_eq, hseat_B]
    have hsiR : seating (i + 1) = grpB vR := by
      rw [← hi_seat] at hR_eq
      rw [hR_eq, hseat_B]
    have hlt_iff :
        (pref (seating i)).lt ⟨seating (i + 1), hR⟩ ⟨seating (i - 1), hL⟩ ↔
          (prefA u).lt vR vL :=
      congr_pref hu_grp.symm hsiR hsiL hR (hAB u vR).symm hL (hAB u vL).symm
    have hlt_iff' :
        (pref (seating i)).lt ⟨seating (i - 1), hL⟩ ⟨seating (i + 1), hR⟩ ↔
          (prefA u).lt vL vR :=
      congr_pref hu_grp.symm hsiL hsiR hL (hAB u vL).symm hR (hAB u vR).symm
    constructor
    · intro hlt
      rw [hi_seat]
      exact hpi.mpr (hlt_iff.mp hlt)
    · intro hlt
      have hnotR : ¬ (prefA u).lt vR vL := fun hR' ↦
        @lt_asymm (Fin m) (prefA u).toPreorder _ _ (hlt_iff'.mp hlt) hR'
      have hne : π (seatA u) ≠ .right := fun h ↦ hnotR (hpi.mp h)
      rw [hi_seat]
      exact PrefDir.ne_right_iff_eq_left.mp hne
  · let v : Fin m := ⟨(seating i).val - m, by omega⟩
    have hv_grp : grpB v = seating i := Fin.ext (by
      change m + ((seating i).val - m) = (seating i).val
      omega)
    have hi_seat : i = seatB v := by
      rw [← hi_place, ← hv_grp, hplace_B]
    obtain ⟨uL, uR, hL_eq, hR_eq, hpi⟩ := hB v
    have hsiL : seating (i - 1) = grpA uL := by
      rw [← hi_seat] at hL_eq
      rw [hL_eq, hseat_A]
    have hsiR : seating (i + 1) = grpA uR := by
      rw [← hi_seat] at hR_eq
      rw [hR_eq, hseat_A]
    have hlt_iff :
        (pref (seating i)).lt ⟨seating (i - 1), hL⟩ ⟨seating (i + 1), hR⟩ ↔
          (prefB v).lt uL uR :=
      congr_pref hv_grp.symm hsiL hsiR hL (hAB uL v) hR (hAB uR v)
    have hlt_iff' :
        (pref (seating i)).lt ⟨seating (i + 1), hR⟩ ⟨seating (i - 1), hL⟩ ↔
          (prefB v).lt uR uL :=
      congr_pref hv_grp.symm hsiR hsiL hR (hAB uR v) hL (hAB uL v)
    constructor
    · intro hlt
      have hnotL : ¬ (prefB v).lt uL uR := fun hL' ↦
        @lt_asymm (Fin m) (prefB v).toPreorder _ _ (hlt_iff'.mp hlt) hL'
      have hne : π (seatB v) ≠ .left := fun h ↦ hnotL (hpi.mp h)
      rw [hi_seat]
      exact PrefDir.ne_left_iff_eq_right.mp hne
    · intro hlt
      rw [hi_seat]
      exact hpi.mpr (hlt_iff.mp hlt)

end BipartiteSeating

end Papers.arxiv_2411_09716
