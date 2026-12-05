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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Exact Probability That a Given Person Is Unmatched

This module formalizes Section 5 (`\label{sec:prob-unmatched}`) and Appendix A
(`\label{prop:thm1-even}`) of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`), proving
Theorem 1 (`\label{thm1}`) and its corollaries from Section 1 (`\label{fig:thm1}`):

1. **Formal definition of $f(n)$ (`unmatchedProbGivenPref`, `probUnmatched`,
   `probUnmatched_eq_expectation`)**: for preferences $\pi \in \Pi_n$ drawn uniformly at random,
   $f(n)$ is the probability that seat `i` is unmatched (using the unique stable matching when $\pi$
   is regular, $0$ when $\pi$ is irregular and $n$ is even, and $1/n$ when $\pi$ is irregular and
   $n$ is odd).
2. **Double geometric sum identity (`even_double_sum_eq`, `\label{prop:thm1-even}`)**:
   $$\sum_{c=1}^{m-2} \left(\frac{1}{2}\right)^{2c} \sum_{d=1}^{m-1-c} \left(\frac{1}{2}\right)^{2d}
     = \frac{1}{9} - \left(\frac{1}{4}\right)^{m}\left(\frac{4m}{3} - \frac{8}{9}\right).$$
3. **Exact formulas for even and odd $n$ (`probUnmatched_even`, `probUnmatched_odd`,
   `\label{thm1}`)**:
   $$f(n) = \frac{1}{9} - \left(\frac{1}{2}\right)^n\left(\frac{2n}{3} - \frac{8}{9}\right)
   \quad (n\text{ even}), \qquad
   f(n) = \frac{1}{9} + \left(\frac{1}{2}\right)^n\left(\frac{2n}{3} - \frac{8}{9}
     + \frac{2}{n}\right) \quad (n\text{ odd}).$$
4. **Asymptotic limit, parity bounds, and small-$n$ table (`tendsto_probUnmatched`,
   `one_ninth_lt_probUnmatched_of_odd`, `probUnmatched_lt_one_ninth_of_even`)**:
   $\lim_{n \to \infty} f(n) = 1/9$, $f(n) > 1/9$ for all odd $n \ge 1$, $f(n) < 1/9$ for all even
   $n \ge 2$, and exact values for $1 \le n \le 12$.

## Main declarations

- `Papers.«arxiv-2411.09716».unmatchedProbGivenPref`: conditional probability that seat `i` is
  unmatched given preference profile `π`.
- `Papers.«arxiv-2411.09716».probUnmatched`: probability $f(n)$ that seat `i` is unmatched under
  uniform random preferences $\pi \in \Pi_n$.
- `Papers.«arxiv-2411.09716».even_double_sum_eq`: closed form for the nested geometric series
  (`\label{prop:thm1-even}`).
- `Papers.«arxiv-2411.09716».probUnmatched_even`, `Papers.«arxiv-2411.09716».probUnmatched_odd`:
  Theorem 1 (`\label{thm1}`) for even and odd table sizes.
- `Papers.«arxiv-2411.09716».tendsto_probUnmatched`: convergence $\lim_{n \to \infty} f(n) = 1/9$.
- `Papers.«arxiv-2411.09716».one_ninth_lt_probUnmatched_of_odd`,
  `Papers.«arxiv-2411.09716».probUnmatched_lt_one_ninth_of_even`: strict comparison with $1/9$
  (`\label{fig:thm1}`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- Section 1 (`\label{thm1}`, lines 99–110; `\label{fig:thm1}`, lines 114–153):
  `probUnmatched_odd`, `probUnmatched_even`, `tendsto_probUnmatched`,
  `one_ninth_lt_probUnmatched_of_odd`, `probUnmatched_lt_one_ninth_of_even`, and small-$n$ values.
- `sec:prob-unmatched` (lines 341–364): `unmatchedProbGivenPref`, `probUnmatched`, and the even
  case of `probUnmatched_even`.
- Appendix A (`\label{prop:thm1-even}`, lines 424–473): `even_double_sum_eq` and the odd case
  `probUnmatched_odd`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast
open Filter Topology

/-! ### 1. Definition of $f(n)$ (`sec:prob-unmatched`) -/

section Definition

/-- Conditional probability that person `i` is unmatched at an `n`-person table given preference
profile `π`:
- `1` if `π` is regular and `i` is unmatched in `uniqueStableMatching π hreg`, `0` if matched;
- `0` if `π` is irregular and `n` is even;
- `1 / n` if `π` is irregular and `n` is odd. -/
noncomputable def unmatchedProbGivenPref (n : ℕ) [NeZero n] (π : PrefProfile n) (i : Fin n) : ℝ :=
  if hreg : IsRegular π then
    if (uniqueStableMatching π hreg).IsUnmatched i then 1 else 0
  else if Even n then
    0
  else
    1 / (n : ℝ)

private lemma unmatchedProbGivenPref_of_isRegular {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hreg : IsRegular π) (i : Fin n) :
    unmatchedProbGivenPref n π i =
      if Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i) then 1 else 0 := by
  simp only [unmatchedProbGivenPref, dite_eq_left hreg, isUnmatched_uniqueStableMatching_iff hreg i]

private lemma unmatchedProbGivenPref_of_not_isRegular {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hreg : ¬ IsRegular π) (i : Fin n) :
    unmatchedProbGivenPref n π i = if Even n then 0 else 1 / (n : ℝ) := by
  simp only [unmatchedProbGivenPref, dite_eq_right hreg]

/-- Probability $f(n)$ that person `i` is unmatched at a table with `n` people under uniformly
random preferences $\pi \in \Pi_n$. -/
noncomputable def probUnmatched (n : ℕ) [NeZero n] (i : Fin n) : ℝ :=
  (∑ π : PrefProfile n, unmatchedProbGivenPref n π i) / (2 : ℝ) ^ n

/-- `probUnmatched n i` equals the expectation of `unmatchedProbGivenPref n · i` under the
uniform distribution over all `Fintype.card (PrefProfile n) = 2 ^ n` preference profiles. -/
theorem probUnmatched_eq_expectation (n : ℕ) [NeZero n] (i : Fin n) :
    probUnmatched n i =
      ∑ π : PrefProfile n,
        (1 / (Fintype.card (PrefProfile n) : ℝ)) * unmatchedProbGivenPref n π i := by
  rw [probUnmatched, ← Finset.mul_sum, div_eq_inv_mul]
  congr 1
  simp

end Definition

/-! ### 2. Nested geometric sum identity (`prop:thm1-even`) -/

section DoubleSum

/-- Exact closed form for the double geometric sum in Appendix A (`\label{prop:thm1-even}`). -/
theorem even_double_sum_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ c ∈ Finset.Icc 1 (m - 2), (1 / 2 : ℝ) ^ (2 * c) *
      ∑ d ∈ Finset.Icc 1 (m - 1 - c), (1 / 2 : ℝ) ^ (2 * d) =
      1 / 9 - (1 / 4 : ℝ) ^ m * (4 * (m : ℝ) / 3 - 8 / 9) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
      norm_num
    · rcases m with _ | k
      · simp
        norm_num
      · have ih' := ih (by omega)
        have hsub1 : k + 3 - 2 = k + 1 := by omega
        have hsub2 : k + 2 - 2 = k := by omega
        rw [hsub1, Finset.sum_Icc_succ_top (by omega)]
        rw [hsub2] at ih'
        have hsplit :
            ∑ c ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (2 * c) *
              ∑ d ∈ Finset.Icc 1 (k + 3 - 1 - c), (1 / 2 : ℝ) ^ (2 * d) =
            (∑ c ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (2 * c) *
              ∑ d ∈ Finset.Icc 1 (k + 2 - 1 - c), (1 / 2 : ℝ) ^ (2 * d)) +
            ∑ c ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ (k + 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_Icc] at hc
          have htop : k + 3 - 1 - c = (k + 2 - 1 - c) + 1 := by omega
          rw [htop, Finset.sum_Icc_succ_top (by omega), mul_add]
          congr 1
          have hpow_c : (1 / 2 : ℝ) ^ (2 * c) = (1 / 4 : ℝ) ^ c := by
            rw [pow_mul]; norm_num
          have hpow_d : (1 / 2 : ℝ) ^ (2 * (k + 2 - 1 - c + 1)) =
              (1 / 4 : ℝ) ^ (k + 2 - c) := by
            have heq : k + 2 - 1 - c + 1 = k + 2 - c := by omega
            rw [heq, pow_mul]; norm_num
          rw [hpow_c, hpow_d, ← pow_add, Nat.add_sub_of_le (by omega)]
        have hlast : (1 / 2 : ℝ) ^ (2 * (k + 1)) *
            ∑ d ∈ Finset.Icc 1 (k + 3 - 1 - (k + 1)), (1 / 2 : ℝ) ^ (2 * d) =
            (1 / 4 : ℝ) ^ (k + 2) := by
          have h1 : k + 3 - 1 - (k + 1) = 1 := by omega
          rw [h1, Finset.Icc_self, Finset.sum_singleton]
          have hpow1 : (1 / 2 : ℝ) ^ (2 * (k + 1)) = (1 / 4 : ℝ) ^ (k + 1) := by
            rw [pow_mul]; norm_num
          rw [hpow1]
          ring
        rw [hsplit, ih', hlast, Finset.sum_const, Nat.card_Icc]
        have hcard : k + 1 - 1 = k := by omega
        rw [hcard, nsmul_eq_mul]
        push_cast
        have hp1 : (1 / 4 : ℝ) ^ (k + 2) = 4 * (1 / 4 : ℝ) ^ (k + 3) := by
          rw [pow_succ]; ring
        rw [hp1]
        ring

end DoubleSum

/-! ### 3. Counting profiles with given even directional distances -/

section ProfileCounting

private lemma card_profiles_agreeing_on {n : ℕ} (S : Finset (Fin n)) (f : Fin n → PrefDir) :
    (Finset.univ.filter (fun π : PrefProfile n ↦ ∀ j ∈ S, π j = f j)).card = 2 ^ (n - S.card) := by
  let e : {π : PrefProfile n // ∀ j ∈ S, π j = f j} ≃ ({j : Fin n // j ∉ S} → PrefDir) :=
    { toFun := fun ⟨π, _⟩ j ↦ π j.1
      invFun := fun g ↦
        ⟨fun j ↦ if hj : j ∈ S then f j else g ⟨j, hj⟩,
         fun j hj ↦ dite_eq_left hj⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext j
        by_cases hj : j ∈ S
        · simp [hj, hπ j hj]
        · simp [hj]
      right_inv := fun g ↦ by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_prefDir]
  congr 1
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun j : Fin n ↦ j ∉ S) = Finset.univ \ S := by
    ext j; simp
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma sub_natCast_ne_add_natCast {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n) :
    i - (a : Fin n) ≠ i + (b : Fin n) := by
  intro heq
  have h1 : i + (b : Fin n) + (a : Fin n) = i := by
    rw [← heq, sub_add_cancel]
  have hsum : (a : Fin n) + (b : Fin n) = 0 := by
    have h2 : (a : Fin n) + (b : Fin n) = (i + (b : Fin n) + (a : Fin n)) - i := by abel
    rw [h2, h1, sub_self]
  rw [← Nat.cast_add] at hsum
  have hv : ((a + b : ℕ) : Fin n).val = (0 : Fin n).val := by rw [hsum]
  simp only [Fin.val_natCast, Fin.val_zero] at hv
  rw [Nat.mod_eq_of_lt hab] at hv
  omega

private lemma sub_natCast_eq_add_natCast_of_add_eq {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ}
    (hab : a + b = n) :
    i - (a : Fin n) = i + (b : Fin n) := by
  rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add, add_comm b a, hab, Fin.natCast_self, add_zero]

private lemma natCast_fin_injOn {n : ℕ} [NeZero n] :
    Set.InjOn (fun k : ℕ ↦ (k : Fin n)) (Finset.Icc 1 n) := by
  intro x hx y hy hxy
  rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
  have hv : ((x : Fin n)).val = ((y : Fin n)).val := congrArg Fin.val hxy
  simp only [Fin.val_natCast] at hv
  by_cases hxn : x = n <;> by_cases hyn : y = n
  · omega
  · rw [hxn, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [hyn, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hv

private lemma sub_natCast_injOn {n : ℕ} [NeZero n] (i : Fin n) {A : ℕ} (hA : A ≤ n) :
    Set.InjOn (fun k : ℕ ↦ i - (k : Fin n)) (Finset.Icc 1 A) := by
  intro x hx y hy hxy
  rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
  exact natCast_fin_injOn (Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hA⟩)
    (Finset.mem_Icc.mpr ⟨hy.1, hy.2.trans hA⟩) (sub_right_inj.mp hxy)

private lemma add_natCast_injOn {n : ℕ} [NeZero n] (i : Fin n) {B : ℕ} (hB : B ≤ n) :
    Set.InjOn (fun k : ℕ ↦ i + (k : Fin n)) (Finset.Icc 1 B) := by
  intro x hx y hy hxy
  rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
  exact natCast_fin_injOn (Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hB⟩)
    (Finset.mem_Icc.mpr ⟨hy.1, hy.2.trans hB⟩) (add_left_cancel hxy)

private lemma card_dist_eq_of_add_lt {n : ℕ} [NeZero n] (i : Fin n) {s t : ℕ}
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hst : s + t < n) :
    (Finset.univ.filter (fun π : PrefProfile n ↦
      leftDistToRight π i = s ∧ rightDistToLeft π i = t)).card = 2 ^ (n - (s + t)) := by
  let SL : Finset (Fin n) := (Finset.Icc 1 s).image (fun k : ℕ ↦ i - (k : Fin n))
  let SR : Finset (Fin n) := (Finset.Icc 1 t).image (fun k : ℕ ↦ i + (k : Fin n))
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [Finset.mem_image] at hxL hxR
    rcases hxL with ⟨a, ha, rfl⟩
    rcases hxR with ⟨b, hb, hab⟩
    rw [Finset.mem_Icc] at ha hb
    exact sub_natCast_ne_add_natCast i ha.1 hb.1 (by omega) hab.symm
  have hcardL : SL.card = s := by
    rw [Finset.card_image_of_injOn (sub_natCast_injOn i (by omega)), Nat.card_Icc]
    omega
  have hcardR : SR.card = t := by
    rw [Finset.card_image_of_injOn (add_natCast_injOn i (by omega)), Nat.card_Icc]
    omega
  let S := SL ∪ SR
  have hcardS : S.card = s + t := by
    rw [Finset.card_union_of_disjoint hdisj, hcardL, hcardR]
  let f : Fin n → PrefDir := fun j ↦
    if j = i - (s : Fin n) then .right
    else if j ∈ SL then .left
    else if j = i + (t : Fin n) then .left
    else .right
  have hiff : ∀ π : PrefProfile n,
      (leftDistToRight π i = s ∧ rightDistToLeft π i = t) ↔ ∀ j ∈ S, π j = f j := by
    intro π
    rw [leftDistToRight_eq_iff hs1, rightDistToLeft_eq_iff ht1]
    constructor
    · rintro ⟨⟨hsR, hsmin⟩, ⟨htL, htmin⟩⟩ j hj
      rw [Finset.mem_union] at hj
      rcases hj with hjL | hjR
      · rw [Finset.mem_image] at hjL
        rcases hjL with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le hk.2 with rfl | hlt
        · simp [f, hsR]
        · have hne : i - (k : Fin n) ≠ i - (s : Fin n) := fun h ↦
            by have := sub_natCast_injOn i (by omega) (Finset.mem_Icc.mpr hk)
                (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩) h; omega
          have hmem : i - (k : Fin n) ∈ SL :=
            Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩
          simp [f, hne, hmem, hsmin k hk.1 hlt]
      · rw [Finset.mem_image] at hjR
        rcases hjR with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        have hnotSL : i + (k : Fin n) ∉ SL := fun h ↦
          Finset.disjoint_left.mp hdisj h (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩)
        have hne_s : i + (k : Fin n) ≠ i - (s : Fin n) :=
          (sub_natCast_ne_add_natCast i hs1 hk.1 (by omega)).symm
        rcases eq_or_lt_of_le hk.2 with rfl | hlt
        · simp [f, hne_s, hnotSL, htL]
        · have hne_t : i + (k : Fin n) ≠ i + (t : Fin n) := fun h ↦
            by have := add_natCast_injOn i (by omega) (Finset.mem_Icc.mpr hk)
                (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩) h; omega
          simp [f, hne_s, hnotSL, hne_t, htmin k hk.1 hlt]
    · intro hagree
      refine ⟨⟨?_, fun k hk1 hks ↦ ?_⟩, ⟨?_, fun k hk1 hkt ↦ ?_⟩⟩
      · have hmem : i - (s : Fin n) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩, rfl⟩)
        simpa [f] using hagree _ hmem
      · have hmemSL : i - (k : Fin n) ∈ SL :=
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hks.le⟩, rfl⟩
        have hne : i - (k : Fin n) ≠ i - (s : Fin n) := fun h ↦
          by have := sub_natCast_injOn i (by omega) (Finset.mem_Icc.mpr ⟨hk1, hks.le⟩)
              (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩) h; omega
        simpa [f, hne, hmemSL] using hagree _ (Finset.mem_union_left _ hmemSL)
      · have hmem : i + (t : Fin n) ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, rfl⟩)
        have hnotSL : i + (t : Fin n) ∉ SL := fun h ↦
          Finset.disjoint_left.mp hdisj h
            (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, rfl⟩)
        have hne_s : i + (t : Fin n) ≠ i - (s : Fin n) :=
          (sub_natCast_ne_add_natCast i hs1 ht1 (by omega)).symm
        simpa [f, hne_s, hnotSL] using hagree _ hmem
      · have hmemSR : i + (k : Fin n) ∈ SR :=
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkt.le⟩, rfl⟩
        have hnotSL : i + (k : Fin n) ∉ SL := fun h ↦ Finset.disjoint_left.mp hdisj h hmemSR
        have hne_s : i + (k : Fin n) ≠ i - (s : Fin n) :=
          (sub_natCast_ne_add_natCast i hs1 hk1 (by omega)).symm
        have hne_t : i + (k : Fin n) ≠ i + (t : Fin n) := fun h ↦
          by have := add_natCast_injOn i (by omega) (Finset.mem_Icc.mpr ⟨hk1, hkt.le⟩)
              (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩) h; omega
        simpa [f, hne_s, hnotSL, hne_t] using hagree _ (Finset.mem_union_right _ hmemSR)
  have hfilt : Finset.univ.filter (fun π : PrefProfile n ↦
      leftDistToRight π i = s ∧ rightDistToLeft π i = t) =
      Finset.univ.filter (fun π : PrefProfile n ↦ ∀ j ∈ S, π j = f j) := by
    ext π; simp [hiff]
  rw [hfilt, card_profiles_agreeing_on, hcardS]

private lemma card_dist_eq_of_add_eq_succ {n : ℕ} [NeZero n] (i : Fin n) {s t : ℕ}
    (hs2 : 2 ≤ s) (ht2 : 2 ≤ t) (hst : s + t = n + 1) :
    (Finset.univ.filter (fun π : PrefProfile n ↦
      leftDistToRight π i = s ∧ rightDistToLeft π i = t)).card = 2 := by
  let SL' : Finset (Fin n) := (Finset.Icc 1 (s - 1)).image (fun k : ℕ ↦ i - (k : Fin n))
  let SR' : Finset (Fin n) := (Finset.Icc 1 (t - 1)).image (fun k : ℕ ↦ i + (k : Fin n))
  have hdisj : Disjoint SL' SR' := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [Finset.mem_image] at hxL hxR
    rcases hxL with ⟨a, ha, rfl⟩
    rcases hxR with ⟨b, hb, hab⟩
    rw [Finset.mem_Icc] at ha hb
    exact sub_natCast_ne_add_natCast i ha.1 hb.1 (by omega) hab.symm
  have hcardL : SL'.card = s - 1 := by
    rw [Finset.card_image_of_injOn (sub_natCast_injOn i (by omega)), Nat.card_Icc]
    omega
  have hcardR : SR'.card = t - 1 := by
    rw [Finset.card_image_of_injOn (add_natCast_injOn i (by omega)), Nat.card_Icc]
    omega
  let S := SL' ∪ SR'
  have hcardS : S.card = n - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hcardL, hcardR]
    omega
  let f : Fin n → PrefDir := fun j ↦ if j ∈ SL' then .left else .right
  have h_sub_s : i - (s : Fin n) = i + ((t - 1 : ℕ) : Fin n) := by
    rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
    have hsum : t - 1 + s = n := by omega
    rw [hsum, Fin.natCast_self, add_zero]
  have h_add_t : i + (t : Fin n) = i - ((s - 1 : ℕ) : Fin n) := by
    symm
    rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
    have hsum : t + (s - 1) = n := by omega
    rw [hsum, Fin.natCast_self, add_zero]
  have hiff : ∀ π : PrefProfile n,
      (leftDistToRight π i = s ∧ rightDistToLeft π i = t) ↔ ∀ j ∈ S, π j = f j := by
    intro π
    rw [leftDistToRight_eq_iff (by omega), rightDistToLeft_eq_iff (by omega)]
    constructor
    · rintro ⟨⟨_, hsmin⟩, ⟨_, htmin⟩⟩ j hj
      rw [Finset.mem_union] at hj
      rcases hj with hjL | hjR
      · rw [Finset.mem_image] at hjL
        rcases hjL with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        have hmem : i - (k : Fin n) ∈ SL' := Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩
        simp [f, hmem, hsmin k hk.1 (by omega)]
      · rw [Finset.mem_image] at hjR
        rcases hjR with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        have hnotSL : i + (k : Fin n) ∉ SL' := fun h ↦
          Finset.disjoint_left.mp hdisj h (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩)
        simp [f, hnotSL, htmin k hk.1 (by omega)]
    · intro hagree
      refine ⟨⟨?_, fun k hk1 hks ↦ ?_⟩, ⟨?_, fun k hk1 hkt ↦ ?_⟩⟩
      · rw [h_sub_s]
        have hmemSR : i + ((t - 1 : ℕ) : Fin n) ∈ SR' :=
          Finset.mem_image.mpr ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
        have hnotSL : i + ((t - 1 : ℕ) : Fin n) ∉ SL' := fun h ↦
          Finset.disjoint_left.mp hdisj h hmemSR
        simpa [f, hnotSL] using hagree _ (Finset.mem_union_right _ hmemSR)
      · have hmemSL : i - (k : Fin n) ∈ SL' :=
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_pred_of_lt hks⟩, rfl⟩
        simpa [f, hmemSL] using hagree _ (Finset.mem_union_left _ hmemSL)
      · rw [h_add_t]
        have hmemSL : i - ((s - 1 : ℕ) : Fin n) ∈ SL' :=
          Finset.mem_image.mpr ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
        simpa [f, hmemSL] using hagree _ (Finset.mem_union_left _ hmemSL)
      · have hmemSR : i + (k : Fin n) ∈ SR' :=
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_pred_of_lt hkt⟩, rfl⟩
        have hnotSL : i + (k : Fin n) ∉ SL' := fun h ↦ Finset.disjoint_left.mp hdisj h hmemSR
        simpa [f, hnotSL] using hagree _ (Finset.mem_union_right _ hmemSR)
  have hfilt : Finset.univ.filter (fun π : PrefProfile n ↦
      leftDistToRight π i = s ∧ rightDistToLeft π i = t) =
      Finset.univ.filter (fun π : PrefProfile n ↦ ∀ j ∈ S, π j = f j) := by
    ext π; simp [hiff]
  rw [hfilt, card_profiles_agreeing_on, hcardS]
  have hn1 : n - (n - 1) = 1 := by omega
  rw [hn1, pow_one]

private lemma not_exists_dist_of_add_eq_or_ge {n : ℕ} [NeZero n] (π : PrefProfile n) (i : Fin n)
    {s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hs : leftDistToRight π i = s) (ht : rightDistToLeft π i = t) :
    s + t < n ∨ s + t = n + 1 := by
  have hs_le : s ≤ n := hs ▸ leftDistToRight_le π i
  have ht_le : t ≤ n := ht ▸ rightDistToLeft_le π i
  by_contra hno
  rw [not_or] at hno
  have hge : s + t = n ∨ n + 2 ≤ s + t := by omega
  rcases hge with heq | hge2
  · have hR : π (i - (s : Fin n)) = .right := by
      have hex : ∃ j, π j = .right :=
        exists_eq_right_of_one_le_leftDistToRight (hs.symm ▸ hs1)
      exact hs ▸ apply_sub_leftDistToRight hex i
    have hL : π (i + (t : Fin n)) = .left := by
      have hex : ∃ j, π j = .left :=
        exists_eq_left_of_one_le_rightDistToLeft (ht.symm ▸ ht1)
      exact ht ▸ apply_add_rightDistToLeft hex i
    have hpt : i - (s : Fin n) = i + (t : Fin n) := by
      rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add, add_comm t s, heq,
        Fin.natCast_self, add_zero]
    rw [hpt, hL] at hR
    cases hR
  · have hR1 : π (i + ((n - s + 1 : ℕ) : Fin n)) = .right := by
      have hlt_t : n - s + 1 < rightDistToLeft π i := by rw [ht]; omega
      exact apply_add_of_lt_rightDistToLeft (by omega) hlt_t
    have hL1 : π (i - ((s - 1 : ℕ) : Fin n)) = .left := by
      have hlt_s : s - 1 < leftDistToRight π i := by rw [hs]; omega
      exact apply_sub_of_lt_leftDistToRight (by omega) hlt_s
    have heq1 : i + ((n - s + 1 : ℕ) : Fin n) = i - ((s - 1 : ℕ) : Fin n) := by
      symm
      rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
      have hsum : n - s + 1 + (s - 1) = n := by omega
      rw [hsum, Fin.natCast_self, add_zero]
    rw [← heq1, hR1] at hL1
    cases hL1

end ProfileCounting

/-! ### 4. Theorem 1 (`\label{thm1}`) for even and odd table sizes -/

section Theorem1

/-- **Theorem 1 (Even case, `\label{thm1}`)**: for any even table size $n \ge 2$ (`[NeZero n]`)
and any person `i : Fin n`, the probability $f(n)$ that person `i` is unmatched is
$$\frac{1}{9} - \left(\frac{1}{2}\right)^n\left(\frac{2n}{3} - \frac{8}{9}\right).$$ -/
theorem probUnmatched_even {n : ℕ} [NeZero n] (heven : Even n) (i : Fin n) :
    probUnmatched n i =
      1 / 9 - (1 / 2 : ℝ) ^ n * (2 * (n : ℝ) / 3 - 8 / 9) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by
    have h0 : m + m ≠ 0 := NeZero.ne (m + m)
    omega
  have hev_mm : Even (m + m) := ⟨m, rfl⟩
  rw [probUnmatched]
  have hterm : ∀ π : PrefProfile (m + m),
      unmatchedProbGivenPref (m + m) π i =
        if IsRegular π ∧ Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i) then 1 else 0 := by
    intro π
    by_cases hreg : IsRegular π
    · simp [unmatchedProbGivenPref_of_isRegular hreg, hreg]
    · simp [unmatchedProbGivenPref_of_not_isRegular hreg, hreg, hev_mm]
  simp_rw [hterm, Finset.sum_boole]
  let P := Finset.univ.filter (fun π : PrefProfile (m + m) ↦
    IsRegular π ∧ Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i))
  let pairs := (Finset.Icc 1 (m - 2)).sigma (fun c ↦ Finset.Icc 1 (m - 1 - c))
  have hbi : P.card = ∑ p ∈ pairs,
      (Finset.univ.filter (fun π : PrefProfile (m + m) ↦
        leftDistToRight π i = 2 * p.1 ∧ rightDistToLeft π i = 2 * p.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        pairs, Finset.mem_sigma, Finset.mem_Icc]
      constructor
      · rintro ⟨hreg, hsev, htev⟩
        obtain ⟨c, hc⟩ := hsev
        obtain ⟨d, hd⟩ := htev
        have hs1 : 1 ≤ leftDistToRight π i := hreg.leftDistToRight_pos i
        have ht1 : 1 ≤ rightDistToLeft π i := hreg.rightDistToLeft_pos i
        have hlt := not_exists_dist_of_add_eq_or_ge π i hs1 ht1 (by omega) (by omega)
        have hsum_lt : 2 * c + 2 * d < m + m := by omega
        refine ⟨⟨c, d⟩, ?_, ?_, ?_⟩
        · dsimp only
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · dsimp only; omega
        · dsimp only; omega
      · rintro ⟨⟨c, d⟩, ⟨⟨hc1, _⟩, ⟨hd1, _⟩⟩, hs, ht⟩
        have hs' : leftDistToRight π i = 2 * c := hs
        have ht' : rightDistToLeft π i = 2 * d := ht
        have hs_pos : 1 ≤ leftDistToRight π i := by rw [hs']; omega
        have ht_pos : 1 ≤ rightDistToLeft π i := by rw [ht']; omega
        have hR : ∃ j, π j = .right := exists_eq_right_of_one_le_leftDistToRight hs_pos
        have hL : ∃ j, π j = .left := exists_eq_left_of_one_le_rightDistToLeft ht_pos
        exact ⟨⟨hR, hL⟩, ⟨c, by omega⟩, ⟨d, by omega⟩⟩
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne
      rcases p₁ with ⟨c₁, d₁⟩
      rcases p₂ with ⟨c₂, d₂⟩
      dsimp only at h1 h2
      congr <;> omega
  rw [hbi]
  have hsum_eq :
      ((∑ p ∈ pairs,
        (Finset.univ.filter (fun π : PrefProfile (m + m) ↦
          leftDistToRight π i = 2 * p.1 ∧ rightDistToLeft π i = 2 * p.2)).card : ℕ) : ℝ) /
        (2 : ℝ) ^ (m + m) =
      ∑ c ∈ Finset.Icc 1 (m - 2), (1 / 2 : ℝ) ^ (2 * c) *
        ∑ d ∈ Finset.Icc 1 (m - 1 - c), (1 / 2 : ℝ) ^ (2 * d) := by
    rw [Finset.sum_sigma]
    push_cast
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_Icc] at hc
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    rw [card_dist_eq_of_add_lt i (by omega) (by omega) (by omega), ← div_eq_mul_inv]
    push_cast
    have hne : (2 : ℝ) ^ (m + m - (2 * c + 2 * d)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow_eq : (2 : ℝ) ^ (m + m) =
        (2 : ℝ) ^ (m + m - (2 * c + 2 * d)) * (2 : ℝ) ^ (2 * c + 2 * d) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_eq, div_mul_eq_div_div, div_self hne, one_div, pow_add, mul_inv,
      ← inv_pow, ← inv_pow, ← one_div]
  rw [hsum_eq, even_double_sum_eq m hm]
  push_cast
  have hpow4 : (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + m) := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow4]
  ring

/-- **Theorem 1 (Odd case, `\label{thm1}`)**: for any odd table size $n \ge 1$ (`[NeZero n]`)
and any person `i : Fin n`, the probability $f(n)$ that person `i` is unmatched is
$$\frac{1}{9} + \left(\frac{1}{2}\right)^n
  \left(\frac{2n}{3} - \frac{8}{9} + \frac{2}{n}\right).$$ -/
theorem probUnmatched_odd {n : ℕ} [NeZero n] (hodd : Odd n) (i : Fin n) :
    probUnmatched n i =
      1 / 9 + (1 / 2 : ℝ) ^ n * (2 * (n : ℝ) / 3 - 8 / 9 + 2 / (n : ℝ)) := by
  obtain ⟨k, rfl⟩ := hodd
  let m := k + 1
  have hm : 1 ≤ m := by omega
  rw [probUnmatched]
  have hsplit_pref : ∀ π : PrefProfile (2 * k + 1),
      unmatchedProbGivenPref (2 * k + 1) π i =
        (if IsRegular π ∧ Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i) then 1 else 0) +
        (if IsIrregular π then 1 / ((2 * k + 1 : ℕ) : ℝ) else 0) := by
    intro π
    by_cases hreg : IsRegular π
    · have hirr : ¬ IsIrregular π := fun h ↦ h hreg
      simp [unmatchedProbGivenPref_of_isRegular hreg, hreg, hirr]
    · have hirr : IsIrregular π := hreg
      have hnot_ev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simp [unmatchedProbGivenPref_of_not_isRegular hreg, hreg, hirr, hnot_ev]
  simp_rw [hsplit_pref, Finset.sum_add_distrib]
  have hsum_irr :
      ∑ π : PrefProfile (2 * k + 1),
        (if IsIrregular π then 1 / ((2 * k + 1 : ℕ) : ℝ) else 0) =
      2 / ((2 * k + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    have hcard_irr :
        (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦ IsIrregular π)).card = 2 := by
      rw [Finset.card_eq_two]
      refine ⟨fun _ ↦ .right, fun _ ↦ .left, ?_, ?_⟩
      · intro h
        have : (fun _ : Fin (2 * k + 1) ↦ PrefDir.right) 0 =
            (fun _ : Fin (2 * k + 1) ↦ PrefDir.left) 0 := congrFun h 0
        cases this
      · ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIrregular_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.imp (fun hR ↦ funext hR) (fun hL ↦ funext hL),
          fun h ↦ h.imp (fun hR j ↦ by rw [hR]) (fun hL j ↦ by rw [hL])⟩
    rw [Finset.sum_const, hcard_irr, nsmul_eq_mul]
    ring
  let P := Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
    IsRegular π ∧ Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i))
  let pairsLt := (Finset.Icc 1 (m - 2)).sigma (fun c ↦ Finset.Icc 1 (m - 1 - c))
  let diag := Finset.Icc 1 (m - 1)
  have hP_card : P.card =
      (∑ p ∈ pairsLt,
        (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
          leftDistToRight π i = 2 * p.1 ∧ rightDistToLeft π i = 2 * p.2)).card) +
      ∑ c ∈ diag,
        (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
          leftDistToRight π i = 2 * c ∧ rightDistToLeft π i = 2 * (m - c))).card := by
    have hpart : P =
        (pairsLt.biUnion fun p ↦ Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
          leftDistToRight π i = 2 * p.1 ∧ rightDistToLeft π i = 2 * p.2)) ∪
        (diag.biUnion fun c ↦ Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
          leftDistToRight π i = 2 * c ∧ rightDistToLeft π i = 2 * (m - c))) := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_biUnion, pairsLt, diag, Finset.mem_sigma, Finset.mem_Icc]
      dsimp only [m]
      constructor
      · rintro ⟨hreg, hsev, htev⟩
        obtain ⟨c, hc⟩ := hsev
        obtain ⟨d, hd⟩ := htev
        have hs1 : 1 ≤ leftDistToRight π i := hreg.leftDistToRight_pos i
        have ht1 : 1 ≤ rightDistToLeft π i := hreg.rightDistToLeft_pos i
        rcases not_exists_dist_of_add_eq_or_ge π i hs1 ht1 (by omega) (by omega) with hlt | heq
        · left
          refine ⟨⟨c, d⟩, ?_, ?_, ?_⟩
          · dsimp only
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          · dsimp only; omega
          · dsimp only; omega
        · right
          refine ⟨c, ⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro (⟨⟨c, d⟩, ⟨⟨hc1, _⟩, ⟨hd1, _⟩⟩, hs, ht⟩ | ⟨c, ⟨hc1, hcm⟩, hs, ht⟩)
        · have hs' : leftDistToRight π i = 2 * c := hs
          have ht' : rightDistToLeft π i = 2 * d := ht
          have hs_pos : 1 ≤ leftDistToRight π i := by rw [hs']; omega
          have ht_pos : 1 ≤ rightDistToLeft π i := by rw [ht']; omega
          have hR : ∃ j, π j = .right := exists_eq_right_of_one_le_leftDistToRight hs_pos
          have hL : ∃ j, π j = .left := exists_eq_left_of_one_le_rightDistToLeft ht_pos
          exact ⟨⟨hR, hL⟩, ⟨c, by omega⟩, ⟨d, by omega⟩⟩
        · have hs_pos : 1 ≤ leftDistToRight π i := by rw [hs]; omega
          have ht_pos : 1 ≤ rightDistToLeft π i := by rw [ht]; omega
          have hR : ∃ j, π j = .right := exists_eq_right_of_one_le_leftDistToRight hs_pos
          have hL : ∃ j, π j = .left := exists_eq_left_of_one_le_rightDistToLeft ht_pos
          exact ⟨⟨hR, hL⟩, ⟨c, by omega⟩, ⟨k + 1 - c, by omega⟩⟩
    rw [hpart, Finset.card_union_of_disjoint, Finset.card_biUnion, Finset.card_biUnion]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne
      rcases p₁ with ⟨c₁, d₁⟩
      rcases p₂ with ⟨c₂, d₂⟩
      dsimp only at h1 h2
      congr <;> omega
    · rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_biUnion, pairsLt, diag, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨⟨c₁, d₁⟩, ⟨_, ⟨_, hcd1⟩⟩, hs1, ht1⟩
      dsimp only at hcd1 hs1 ht1
      rcases h2 with ⟨c₂, ⟨_, hcm2⟩, hs2, ht2⟩
      omega
  have hsum_reg :
      ((P.card : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
        1 / 9 + (1 / 2 : ℝ) ^ (2 * k + 1) * (2 * ((2 * k + 1 : ℕ) : ℝ) / 3 - 8 / 9) := by
    have h1 :
        ((∑ p ∈ pairsLt,
          (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
            leftDistToRight π i = 2 * p.1 ∧ rightDistToLeft π i = 2 * p.2)).card : ℕ) : ℝ) /
          (2 : ℝ) ^ (2 * k + 1) =
        ∑ c ∈ Finset.Icc 1 (m - 2), (1 / 2 : ℝ) ^ (2 * c) *
          ∑ d ∈ Finset.Icc 1 (m - 1 - c), (1 / 2 : ℝ) ^ (2 * d) := by
      rw [Finset.sum_sigma]
      push_cast
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_Icc] at hc
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      rw [card_dist_eq_of_add_lt i (by omega) (by omega) (by omega), ← div_eq_mul_inv]
      push_cast
      have hne : (2 : ℝ) ^ (2 * k + 1 - (2 * c + 2 * d)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow_eq : (2 : ℝ) ^ (2 * k + 1) =
          (2 : ℝ) ^ (2 * k + 1 - (2 * c + 2 * d)) * (2 : ℝ) ^ (2 * c + 2 * d) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow_eq, div_mul_eq_div_div, div_self hne, one_div, pow_add, mul_inv,
        ← inv_pow, ← inv_pow, ← one_div]
    have h2 :
        ((∑ c ∈ diag,
          (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
            leftDistToRight π i = 2 * c ∧ rightDistToLeft π i = 2 * (m - c))).card : ℕ) : ℝ) /
          (2 : ℝ) ^ (2 * k + 1) =
        ((m - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 2) := by
      have hterm_diag : ∀ c ∈ diag,
          (Finset.univ.filter (fun π : PrefProfile (2 * k + 1) ↦
            leftDistToRight π i = 2 * c ∧ rightDistToLeft π i = 2 * (m - c))).card = 2 := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        exact card_dist_eq_of_add_eq_succ i (by omega) (by omega) (by omega)
      rw [Finset.sum_congr rfl hterm_diag, Finset.sum_const, Nat.card_Icc]
      have hcard_d : m - 1 + 1 - 1 = m - 1 := by omega
      rw [hcard_d, nsmul_eq_mul]
      push_cast
      have hexp : 2 * k + 1 = (2 * m - 2) + 1 := by omega
      rw [hexp, pow_succ, mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0),
        div_eq_mul_inv, ← inv_pow, one_div]
    rw [hP_card, Nat.cast_add, add_div, h1, h2, even_double_sum_eq m hm]
    have hpow4 : (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ (2 * m) := by
      rw [pow_mul]; norm_num
    have hpow_m1 : (1 / 2 : ℝ) ^ (2 * m - 2) = 2 * (1 / 2 : ℝ) ^ (2 * k + 1) := by
      have hexp : 2 * k + 1 = (2 * m - 2) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hpow_2m : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
      have hexp : 2 * m = (2 * k + 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (k : ℝ) := by
      have : m - 1 = k := by omega
      rw [this]
    have hm_val : (m : ℝ) = (k : ℝ) + 1 := by
      dsimp [m]; push_cast; ring
    rw [hpow4, hpow_m1, hpow_2m, hm_cast, hm_val]
    push_cast
    ring
  have hirr_term :
      (2 / ((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * k + 1) =
        (1 / 2 : ℝ) ^ (2 * k + 1) * (2 / ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [div_eq_mul_inv, ← inv_pow, one_div]
    ring
  rw [Finset.sum_boole, hsum_irr, add_div, hsum_reg, hirr_term]
  ring

end Theorem1

/-! ### 5. Corollaries: parity comparison with $1/9$, asymptotic limit, and Figure 1 values -/

section Corollaries

/-- For every odd table size $n \ge 1$, the probability $f(n)$ that a person is unmatched strictly
exceeds $1/9$ (`\label{fig:thm1}`). -/
theorem one_ninth_lt_probUnmatched_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (i : Fin n) :
    (1 / 9 : ℝ) < probUnmatched n i := by
  rw [probUnmatched_odd hodd i]
  have hn1 : 1 ≤ (n : ℝ) := by
    have : 1 ≤ n := Nat.pos_of_neZero n
    exact_mod_cast this
  have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hpos_term : (0 : ℝ) < 2 * (n : ℝ) / 3 - 8 / 9 + 2 / (n : ℝ) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_neZero n)) with hn_eq | hn_gt
    · rw [← hn_eq]; norm_num
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
      have h2n : (0 : ℝ) < 2 / (n : ℝ) := by positivity
      linarith
  nlinarith

/-- For every even table size $n \ge 2$, the probability $f(n)$ that a person is unmatched is
strictly less than $1/9$ (`\label{fig:thm1}`). -/
theorem probUnmatched_lt_one_ninth_of_even {n : ℕ} [NeZero n] (heven : Even n) (i : Fin n) :
    probUnmatched n i < (1 / 9 : ℝ) := by
  rw [probUnmatched_even heven i]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    obtain ⟨m, rfl⟩ := heven
    have h0 : m + m ≠ 0 := NeZero.ne (m + m)
    have : 2 ≤ m + m := by omega
    exact_mod_cast this
  have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hpos_term : (0 : ℝ) < 2 * (n : ℝ) / 3 - 8 / 9 := by linarith
  nlinarith

private lemma nat_mul_two_pow_le (n : ℕ) : n * 2 ^ n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have h3 : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := pow_succ 3 (k + 1)
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
      have hk : (k + 2) * 2 ^ (k + 2) = 2 * ((k + 1) * 2 ^ (k + 1)) + 2 * 2 ^ (k + 1) := by
        rw [h2]; ring
      have h23 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      rw [h3]
      nlinarith

private lemma tendsto_nat_mul_half_pow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
  have h_upper : Tendsto (fun n : ℕ ↦ 2 * (3 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun n ↦ by positivity) (fun n ↦ ?_)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * (3 / 4 : ℝ) ^ n ↔
      (n : ℝ) * 2 ^ n ≤ 2 * (3 : ℝ) ^ n := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    calc (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * (3 / 4 : ℝ) ^ n
        ↔ ((n : ℝ) * (2 : ℝ) ^ n) / (4 : ℝ) ^ n ≤ (2 * (3 : ℝ) ^ n) / (4 : ℝ) ^ n := by
          have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ n = ((n : ℝ) * (2 : ℝ) ^ n) / (4 : ℝ) ^ n := by
            have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            rw [h4, one_div, inv_pow]
            field_simp [hpow_pos.ne']
          have h2 : 2 * (3 / 4 : ℝ) ^ n = (2 * (3 : ℝ) ^ n) / (4 : ℝ) ^ n := by
            rw [div_pow]; ring
          rw [h1, h2]
      _ ↔ (n : ℝ) * 2 ^ n ≤ 2 * (3 : ℝ) ^ n := div_le_div_iff_of_pos_right h4_pos
  rw [hle]
  exact_mod_cast nat_mul_two_pow_le n

/-- As the table size $n \to \infty$, the probability $f(n)$ that a given person is unmatched
converges to $1/9$. -/
theorem tendsto_probUnmatched :
    Tendsto (fun n : ℕ ↦ probUnmatched (n + 1) 0) atTop (nhds (1 / 9)) := by
  have hpoly :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
    have hcomp := tendsto_nat_mul_half_pow.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hpow0.comp (tendsto_add_atTop_nat 1)
  have h_even_bound :
      Tendsto
        (fun n : ℕ ↦ (1 / 9 : ℝ) - (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)))
        atTop (nhds (1 / 9)) := by
    simpa using (tendsto_const_nhds (x := (1 / 9 : ℝ))).sub (hpoly.const_mul (2 / 3 : ℝ))
  have h_odd_bound :
      Tendsto (fun n : ℕ ↦ (1 / 9 : ℝ) +
          ((2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) +
            2 * (1 / 2 : ℝ) ^ (n + 1)))
        atTop (nhds (1 / 9)) := by
    simpa using (tendsto_const_nhds (x := (1 / 9 : ℝ))).add
      ((hpoly.const_mul (2 / 3 : ℝ)).add (hpow.const_mul 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    h_even_bound h_odd_bound (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases Nat.even_or_odd (n + 1) with hev | hodd
    · rw [probUnmatched_even hev 0]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) * (8 / 9) := by positivity
      linarith
    · have h1 := one_ninth_lt_probUnmatched_of_odd hodd 0
      have h2 : (1 / 9 : ℝ) -
          (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) ≤ 1 / 9 := by
        have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
          positivity
        linarith
      linarith
  · rcases Nat.even_or_odd (n + 1) with hev | hodd
    · have h1 := probUnmatched_lt_one_ninth_of_even hev 0
      have h2 : (1 / 9 : ℝ) ≤
          1 / 9 + ((2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) +
            2 * (1 / 2 : ℝ) ^ (n + 1)) := by
        have hpos :
            (0 : ℝ) ≤ (2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) +
              2 * (1 / 2 : ℝ) ^ (n + 1) := by
          positivity
        linarith
      linarith
    · rw [probUnmatched_odd hodd 0]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2n : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      nlinarith

/-- Exact rational values of $f(n)$ for small tables $n = 1, 2, 3, 4, 5, 6$ (`\label{fig:thm1}`). -/
theorem probUnmatched_small_values :
    probUnmatched 1 0 = 1 ∧
    probUnmatched 2 0 = 0 ∧
    probUnmatched 3 0 = 1 / 3 ∧
    probUnmatched 4 0 = 0 ∧
    probUnmatched 5 0 = 1 / 5 ∧
    probUnmatched 6 0 = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probUnmatched_odd odd_one 0]; norm_num
  · rw [probUnmatched_even even_two 0]; norm_num
  · rw [probUnmatched_odd (by decide : Odd 3) 0]; norm_num
  · rw [probUnmatched_even (by decide : Even 4) 0]; norm_num
  · rw [probUnmatched_odd (by decide : Odd 5) 0]; norm_num
  · rw [probUnmatched_even (by decide : Even 6) 0]; norm_num

end Corollaries

end Papers.arxiv_2411_09716
