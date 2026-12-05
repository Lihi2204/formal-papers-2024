module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuo Li,
"On the Orthogonality of Generalized Pattern Sequences", arXiv:2406.16411 (v1),
https://arxiv.org/abs/2406.16411v1 (EPTCS 403, 2024, pp. 139-144, doi:10.4204/EPTCS.403.29).
Original paper copyright (c) 2024 Shuo Li, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.List.Intervals
public import Papers.arxiv_2406_16411.Defs

/-!
# Window Substitution and First-Digit Decomposition (`arXiv:2406.16411`)

Canonical first-digit proper decomposition of finite weighted word sets, scale invariance of
window phase multipliers across `b`-adic block lengths, prefix-word generation of generalized
pattern sequences by window operators, aligned `b`-adic block phase factorization, and the
worked base-`3` leading-zero substitution example for the word `002`.

## Main declarations

- **First-digit proper decomposition**:
  `GeneralizedPatternSequence.firstDigitPart`,
  `GeneralizedPatternSequence.firstDigitPart_zero_digit`,
  `GeneralizedPatternSequence.windowFun_firstDigitPart_zero_digit`,
  `GeneralizedPatternSequence.isProperWeightedSet_firstDigitPart`,
  `GeneralizedPatternSequence.maxWordLen_firstDigitPart_le`,
  `GeneralizedPatternSequence.sum_firstDigitPart`,
  `GeneralizedPatternSequence.sum_filter_ne_zero_firstDigitPart`.
- **High-digit phase split and window phase scale invariance**:
  `GeneralizedPatternSequence.digitalSeq_mul_pow_add`,
  `GeneralizedPatternSequence.patternSeq_mul_pow_add`,
  `GeneralizedPatternSequence.windowPhase_pow_add`,
  `GeneralizedPatternSequence.windowPhase_pow_add_of_maxWordLen_le`,
  `GeneralizedPatternSequence.windowPhase_pow_pred`,
  `GeneralizedPatternSequence.patternSeq_mul_pow_add_mul_pow_add`.
- **Prefix word substitution and convergence**:
  `GeneralizedPatternSequence.substWord`,
  `GeneralizedPatternSequence.length_substWord_zero`,
  `GeneralizedPatternSequence.length_substWord`,
  `GeneralizedPatternSequence.length_substWord_lt_succ`,
  `GeneralizedPatternSequence.substWord_succ`,
  `GeneralizedPatternSequence.substWord_succ_Ico`,
  `GeneralizedPatternSequence.substWord_isPrefix`,
  `GeneralizedPatternSequence.getElem_substWord`,
  `GeneralizedPatternSequence.norm_mem_substWord`,
  `GeneralizedPatternSequence.mem_substWord_of_int_weights`,
  `GeneralizedPatternSequence.eventually_getElem_substWord`,
  `GeneralizedPatternSequence.tendsto_substWord`,
  `GeneralizedPatternSequence.exists_proper_window_substitution`.
- **Aligned `b`-adic block phase factorization**:
  `GeneralizedPatternSequence.patternSeq_mul_pow_add_mod`,
  `GeneralizedPatternSequence.exists_norm_eq_one_patternSeq_mul_pow_add`,
  `GeneralizedPatternSequence.sum_Ico_patternSeq_eq_mul_block`,
  `GeneralizedPatternSequence.norm_sum_Ico_patternSeq_eq_mod`.
- **Base-`3` substitution example for `002`**:
  `GeneralizedPatternSequence.blockCount_three_002_step1`,
  `GeneralizedPatternSequence.blockCount_three_002`,
  `GeneralizedPatternSequence.wordPatternSeq_three_002`,
  `GeneralizedPatternSequence.example3SetP`,
  `GeneralizedPatternSequence.example3SetQ`,
  `GeneralizedPatternSequence.firstDigitPart_three_002_one`,
  `GeneralizedPatternSequence.firstDigitPart_three_002_two`,
  `GeneralizedPatternSequence.substWord_three_002_zero`,
  `GeneralizedPatternSequence.substWord_three_002_succ`,
  `GeneralizedPatternSequence.getElem_substWord_three_002`,
  `GeneralizedPatternSequence.tendsto_substWord_three_002`.

## Source correspondence

All references are to `blockcounting.tex` (`arXiv:2406.16411v1`):
- Section 2, Theorem 3 (`\label{thm:subst}`, lines 172–180): `firstDigitPart`, `substWord`,
  `substWord_succ`, `getElem_substWord`, `tendsto_substWord`, and
  `exists_proper_window_substitution` (generalizing to arbitrary `m : ℕ` without requiring
  `1 < m`).
- Section 3, structural phase identities supporting Theorems 4 and 5 (lines 185–212):
  `patternSeq_mul_pow_add`, `windowPhase_pow_add`, `windowPhase_pow_pred`,
  `patternSeq_mul_pow_add_mul_pow_add`, `sum_Ico_patternSeq_eq_mul_block`, and
  `norm_sum_Ico_patternSeq_eq_mod`.
- Section 3, Example 8 (lines 308–325): `blockCount_three_002_step1`, `blockCount_three_002`,
  `wordPatternSeq_three_002`, `example3SetP`, `example3SetQ`, `firstDigitPart_three_002_one`,
  `firstDigitPart_three_002_two`, `substWord_three_002_zero`, `substWord_three_002_succ`, and
  `tendsto_substWord_three_002`.

## Formalization Notes

None.
-/

namespace GeneralizedPatternSequence

@[expose] public section

/-! ### First-Digit Proper Decomposition -/

/-- Restriction of the properized weighted set `properize b S` to words with leading digit `d`. -/
noncomputable def firstDigitPart (b : ℕ) (S : List (Fin b) →₀ ℝ) (d : Fin b) :
    List (Fin b) →₀ ℝ :=
  (properize b S).filter (fun w ↦ w.head? = some d)

/-- Unfolding formula for `firstDigitPart`. -/
theorem firstDigitPart_def (b : ℕ) (S : List (Fin b) →₀ ℝ) (d : Fin b) :
    firstDigitPart b S d = (properize b S).filter (fun w ↦ w.head? = some d) := rfl

/-- Pointwise evaluation of `firstDigitPart`. -/
@[simp, grind =]
theorem firstDigitPart_apply (b : ℕ) (S : List (Fin b) →₀ ℝ) (d : Fin b) (w : List (Fin b)) :
    firstDigitPart b S d w = if w.head? = some d then properize b S w else 0 := rfl

/-- Support characterization of `firstDigitPart`. -/
@[simp, grind =]
theorem support_firstDigitPart (b : ℕ) (S : List (Fin b) →₀ ℝ) (d : Fin b) :
    (firstDigitPart b S d).support =
      (properize b S).support.filter (fun w ↦ w.head? = some d) := rfl

/-- The first-digit part of the zero weighted set vanishes for every digit. -/
@[simp, grind =]
theorem firstDigitPart_zero_set (b : ℕ) (d : Fin b) :
    firstDigitPart b (0 : List (Fin b) →₀ ℝ) d = 0 := by
  ext w
  simp

/-- `firstDigitPart` is additive in the weighted set `S`. -/
theorem firstDigitPart_add (b : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (d : Fin b) :
    firstDigitPart b (S₁ + S₂) d = firstDigitPart b S₁ d + firstDigitPart b S₂ d := by
  ext w
  simp only [firstDigitPart_apply, properize_add, Finsupp.add_apply]
  split_ifs <;> ring

/-- On an already proper weighted set `P`, `firstDigitPart` simply filters words starting with
digit `d`. -/
theorem firstDigitPart_apply_of_isProperWeightedSet {b : ℕ} {P : List (Fin b) →₀ ℝ}
    (hP : IsProperWeightedSet P) (d : Fin b) (w : List (Fin b)) :
    firstDigitPart b P d w = if w.head? = some d then P w else 0 := by
  rw [firstDigitPart_apply, properize_eq_self_of_isProperWeightedSet hP]

/-- For a valid weighted set `S`, the leading-zero component `firstDigitPart b S d` with
`(d : ℕ) = 0` vanishes identically. -/
theorem firstDigitPart_zero_digit {b : ℕ} {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S)
    {d : Fin b} (hd : (d : ℕ) = 0) :
    firstDigitPart b S d = 0 := by
  ext w
  rw [firstDigitPart_apply, Finsupp.zero_apply]
  split_ifs with hw
  · by_contra hne
    have hprop : IsProperWord w :=
      isProperWeightedSet_properize hS w (Finsupp.mem_support_iff.mpr hne)
    cases w with
    | nil => simp at hw
    | cons d₀ w' =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      exact (isProperWord_cons d₀ w').mp hprop hd
  · rfl

/-- For a valid weighted set `S` and a zero digit `d`, the associated window operator acts as the
identity on every complex list. -/
theorem windowFun_firstDigitPart_zero_digit {b : ℕ} (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {d : Fin b} (hd : (d : ℕ) = 0) (v : List ℂ) :
    windowFun b m (firstDigitPart b S d) v = v := by
  rw [firstDigitPart_zero_digit hS hd, windowFun_zero]

/-- Every first-digit component of a valid weighted set is a proper weighted set. -/
theorem isProperWeightedSet_firstDigitPart {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (d : Fin b) :
    IsProperWeightedSet (firstDigitPart b S d) := by
  rw [isProperWeightedSet_def]
  intro w hw
  exact isProperWeightedSet_properize hS w (Finset.mem_of_mem_filter w hw)

/-- Taking a first-digit component never increases the maximum word length. -/
theorem maxWordLen_firstDigitPart_le (b : ℕ) (S : List (Fin b) →₀ ℝ) (d : Fin b) :
    maxWordLen (firstDigitPart b S d) ≤ maxWordLen S := by
  rw [maxWordLen_le_iff]
  intro w hw
  exact le_trans (length_le_maxWordLen (Finset.mem_of_mem_filter w hw))
    (maxWordLen_properize_le b S)

private lemma finset_sum_finsupp_apply {ι α β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

/-- Every word in `properize b S` for a valid weighted set `S` is accounted for uniquely by its
leading digit across `Fin b`. -/
theorem sum_firstDigitPart {b : ℕ} {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) :
    ∑ d : Fin b, firstDigitPart b S d = properize b S := by
  ext w
  rw [finset_sum_finsupp_apply]
  cases w with
  | nil =>
    simp only [firstDigitPart_apply, List.head?_nil, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero]
    symm
    by_contra hne
    exact (isProperWord_nil b).mp
      (isProperWeightedSet_properize hS [] (Finsupp.mem_support_iff.mpr hne))
  | cons d₀ w' =>
    have hsum :
        (∑ d : Fin b, firstDigitPart b S d (d₀ :: w')) =
          ∑ d : Fin b, if d = d₀ then properize b S (d₀ :: w') else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [firstDigitPart_apply, eq_comm]
    rw [hsum, Finset.sum_ite_eq' Finset.univ d₀]
    simp

/-- Decomposition of `properize b S` into proper components indexed by nonzero leading digits
`1, …, b - 1`. -/
theorem sum_filter_ne_zero_firstDigitPart {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0), firstDigitPart b S d =
      properize b S := by
  rw [← sum_firstDigitPart hS]
  refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd_not ↦ ?_
  have hd_zero : (d : ℕ) = 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hd_not
  rw [firstDigitPart_zero_digit hS hd_zero]

/-! ### Core Properized High-Digit Phase Identity and Window Phase Scale Invariance -/

/-- Additive high-digit split for `digitalSeq`: prepending digit `d` at place `b ^ M` (with
`maxWordLen S ≤ M + 1`) adds the weights of those words in `firstDigitPart b S d` whose window of
length `b ^ M` contains `r < b ^ M`. -/
theorem digitalSeq_mul_pow_add {b : ℕ} (hb : 1 < b) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {M : ℕ} (hM : maxWordLen S ≤ M + 1) (d : Fin b)
    {r : ℕ} (hr : r < b ^ M) :
    digitalSeq b S (d.1 * b ^ M + r) =
      digitalSeq b S r +
        ∑ w ∈ (firstDigitPart b S d).support with
          alpha1 b w * (b ^ M : ℝ) < (r : ℝ) + 1 ∧ (r : ℝ) + 1 ≤ alpha2 b w * (b ^ M : ℝ),
          firstDigitPart b S d w := by
  let S' := properize b S
  have hprop : IsProperWeightedSet S' := isProperWeightedSet_properize hS
  have hlenS' : maxWordLen S' ≤ M + 1 := le_trans (maxWordLen_properize_le b S) hM
  rw [← digitalSeq_properize hb hS (d.1 * b ^ M + r), ← digitalSeq_properize hb hS r,
    digitalSeq_def, digitalSeq_def, Finsupp.sum, Finsupp.sum]
  let Pwin : List (Fin b) → Prop := fun w ↦
    alpha1 b w * (b ^ M : ℝ) < (r : ℝ) + 1 ∧ (r : ℝ) + 1 ≤ alpha2 b w * (b ^ M : ℝ)
  have hterm : ∀ w ∈ S'.support,
      S' w * (blockCount b w (d.1 * b ^ M + r) : ℝ) =
        S' w * (blockCount b w r : ℝ) +
          if w.head? = some d ∧ Pwin w then S' w else 0 := by
    intro w hw
    have hpw : IsProperWord w := hprop w hw
    cases w with
    | nil => exact False.elim ((isProperWord_nil b).mp hpw)
    | cons d₀ w' =>
      have hd₀ : (d₀ : ℕ) ≠ 0 := (isProperWord_cons d₀ w').mp hpw
      have hw'_len : w'.length ≤ M := by
        have h1 : (d₀ :: w').length ≤ M + 1 := le_trans (length_le_maxWordLen hw) hlenS'
        simpa only [List.length_cons, Nat.add_le_add_iff_right] using h1
      rw [blockCount_mul_pow_add_of_isProperWord hb hd₀ w' hw'_len d hr]
      have hwin_iff : Pwin (d₀ :: w') ↔ r / b ^ (M - w'.length) = wordVal b w' := by
        simpa [Pwin] using inWindow_pow_iff hb (d₀ :: w') hw'_len r
      have hcond_iff :
          ((d₀ :: w').head? = some d ∧ Pwin (d₀ :: w')) ↔
            (d = d₀ ∧ r / b ^ (M - w'.length) = wordVal b w') := by
        rw [List.head?_cons, Option.some.injEq, eq_comm, hwin_iff]
      push_cast
      rw [mul_add]
      congr 1
      by_cases hcond : (d₀ :: w').head? = some d ∧ Pwin (d₀ :: w')
      · rw [ite_eq_left hcond, ite_eq_left (hcond_iff.mp hcond), mul_one]
      · rw [ite_eq_right (fun h ↦ False.elim (hcond h)),
          ite_eq_right (fun h ↦ False.elim (hcond (hcond_iff.mpr h))), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_filter, support_firstDigitPart, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [firstDigitPart_apply]
  change (if w.head? = some d ∧ Pwin w then S' w else 0) =
    if w.head? = some d then (if Pwin w then (if w.head? = some d then S' w else 0) else 0) else 0
  by_cases h1 : w.head? = some d <;> by_cases h2 : Pwin w <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]

/-- Multiplicative high-digit phase identity: for `maxWordLen S ≤ M + 1` and `r < b ^ M`,
prepending digit `d` at `b ^ M` multiplies `patternSeq b m S r` by the window phase of
`firstDigitPart b S d` at scale `b ^ M` and position `r`. -/
theorem patternSeq_mul_pow_add {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {M : ℕ} (hM : maxWordLen S ≤ M + 1) (d : Fin b)
    {r : ℕ} (hr : r < b ^ M) :
    patternSeq b m S (d.1 * b ^ M + r) =
      windowPhase b m (firstDigitPart b S d) (b ^ M) r * patternSeq b m S r := by
  rw [patternSeq_def, patternSeq_def, windowPhase_def, Nat.cast_pow,
    digitalSeq_mul_pow_add hb hS hM d hr, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

/-- Scale invariance of `windowPhase` across `b`-adic block lengths: whenever
`maxWordLen P ≤ K + 1`, the window phase of `P` at length `b ^ (K + s)` and index `u` equals the
window phase at length `b ^ K` and quotient index `u / b ^ s`. -/
theorem windowPhase_pow_add {b : ℕ} (hb : 1 < b) (m : ℕ) {P : List (Fin b) →₀ ℝ}
    {K : ℕ} (hK : maxWordLen P ≤ K + 1) (s u : ℕ) :
    windowPhase b m P (b ^ (K + s)) u = windowPhase b m P (b ^ K) (u / b ^ s) := by
  have hsum :
      (∑ w ∈ P.support with
        alpha1 b w * ((b ^ (K + s) : ℕ) : ℝ) < (u : ℝ) + 1 ∧
          (u : ℝ) + 1 ≤ alpha2 b w * ((b ^ (K + s) : ℕ) : ℝ), P w) =
        ∑ w ∈ P.support with
          alpha1 b w * ((b ^ K : ℕ) : ℝ) < ((u / b ^ s : ℕ) : ℝ) + 1 ∧
            ((u / b ^ s : ℕ) : ℝ) + 1 ≤ alpha2 b w * ((b ^ K : ℕ) : ℝ), P w := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw ↦ if_congr ?_ rfl rfl
    have htail_K : w.tail.length ≤ K := by
      have hlen : w.length ≤ K + 1 := le_trans (length_le_maxWordLen hw) hK
      rw [List.length_tail]
      omega
    have htail_Ks : w.tail.length ≤ K + s := le_trans htail_K (Nat.le_add_right K s)
    simp only [Nat.cast_pow]
    rw [inWindow_pow_iff hb w htail_Ks u, inWindow_pow_iff hb w htail_K (u / b ^ s),
      Nat.div_div_eq_div_mul, ← pow_add,
      show s + (K - w.tail.length) = K + s - w.tail.length by omega]
  rw [windowPhase_def, windowPhase_def, hsum]

/-- Scale invariance of `windowPhase` from length `b ^ (l + t)` down to `b ^ l` whenever
`maxWordLen P ≤ l`. -/
theorem windowPhase_pow_add_of_maxWordLen_le {b : ℕ} (hb : 1 < b) (m : ℕ)
    {P : List (Fin b) →₀ ℝ} {l : ℕ} (hl : maxWordLen P ≤ l) (t u : ℕ) :
    windowPhase b m P (b ^ (l + t)) u = windowPhase b m P (b ^ l) (u / b ^ t) :=
  windowPhase_pow_add hb m (le_trans hl (Nat.le_succ l)) t u

/-- Scale invariance of `windowPhase` from length `b ^ l` down to `b ^ (l - 1)` when `1 ≤ l` and
`maxWordLen P ≤ l`, showing constancy on aligned subblocks of size `b`. -/
theorem windowPhase_pow_pred {b : ℕ} (hb : 1 < b) (m : ℕ) {P : List (Fin b) →₀ ℝ}
    {l : ℕ} (hl_pos : 1 ≤ l) (hl : maxWordLen P ≤ l) (y : ℕ) :
    windowPhase b m P (b ^ l) y = windowPhase b m P (b ^ (l - 1)) (y / b) := by
  have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl_pos).symm
  have hK : maxWordLen P ≤ (l - 1) + 1 := hl_eq ▸ hl
  simpa only [← hl_eq, pow_one] using windowPhase_pow_add hb m hK 1 y

/-- Subblock phase factorization at scale `b ^ (l + t)`: for `j < b ^ l` and `k < b ^ t`, the
leading digit `d` at `b ^ (l + t)` contributes the constant phase
`windowPhase b m (firstDigitPart b S d) (b ^ l) j` across the entire `b ^ t`-subblock. -/
theorem patternSeq_mul_pow_add_mul_pow_add {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (t : ℕ) (d : Fin b) {j : ℕ} (hj : j < b ^ l) {k : ℕ} (hk : k < b ^ t) :
    patternSeq b m S (d.1 * b ^ (l + t) + (j * b ^ t + k)) =
      windowPhase b m (firstDigitPart b S d) (b ^ l) j * patternSeq b m S (j * b ^ t + k) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hbt_pos : 0 < b ^ t := pow_pos hb_pos t
  have hr_lt : j * b ^ t + k < b ^ (l + t) := by
    rw [pow_add]
    calc
      j * b ^ t + k < j * b ^ t + b ^ t := Nat.add_lt_add_left hk _
      _ = (j + 1) * b ^ t := by ring
      _ ≤ b ^ l * b ^ t := Nat.mul_le_mul_right _ hj
  have hdiv : (j * b ^ t + k) / b ^ t = j := by
    rw [mul_comm j (b ^ t), Nat.mul_add_div hbt_pos, Nat.div_eq_of_lt hk, add_zero]
  rw [patternSeq_mul_pow_add hb m hS (le_trans hl (by omega)) d hr_lt,
    windowPhase_pow_add_of_maxWordLen_le hb m
      (le_trans (maxWordLen_firstDigitPart_le b S d) hl) t (j * b ^ t + k),
    hdiv]

/-! ### Prefix Word Sequence `substWord` and Window-Substitution Generation -/

/-- Canonical sequence of finite prefix words `(u_t)_{t ∈ ℕ}` generated from the initial block of
length `b ^ l` by applying `windowFun` with `firstDigitPart b S d` across `d ∈ Fin b`. -/
noncomputable def substWord (b m l : ℕ) (S : List (Fin b) →₀ ℝ) : ℕ → List ℂ
  | 0 => List.ofFn (fun j : Fin (b ^ l) ↦ patternSeq b m S j.1)
  | t + 1 =>
    (List.finRange b).flatMap (fun d : Fin b ↦
      if d.1 = 0 then substWord b m l S t
      else windowFun b m (firstDigitPart b S d) (substWord b m l S t))

/-- Initial word `substWord b m l S 0` of length `b ^ l`. -/
theorem substWord_zero_def (b m l : ℕ) (S : List (Fin b) →₀ ℝ) :
    substWord b m l S 0 = List.ofFn (fun j : Fin (b ^ l) ↦ patternSeq b m S j.1) := rfl

/-- Step recurrence formula for `substWord b m l S (t + 1)`. -/
theorem substWord_succ_def (b m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) :
    substWord b m l S (t + 1) =
      (List.finRange b).flatMap (fun d : Fin b ↦
        if d.1 = 0 then substWord b m l S t
        else windowFun b m (firstDigitPart b S d) (substWord b m l S t)) := rfl

private lemma flatMap_uniform_length {α β : Type*} (ds : List α) (g : α → List β) (L : ℕ)
    (hL : ∀ d ∈ ds, (g d).length = L) :
    (ds.flatMap g).length = ds.length * L := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hL d List.mem_cons_self, ih (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))]
    ring

private lemma getElem_flatMap_uniform {α β : Type*} (ds : List α) (g : α → List β) {L : ℕ}
    (hL_pos : 0 < L) (hL : ∀ d ∈ ds, (g d).length = L) {n : ℕ}
    (hn : n < (ds.flatMap g).length) :
    (ds.flatMap g)[n] =
      (g (ds[n / L]'(by
        rw [flatMap_uniform_length ds g L hL, mul_comm] at hn
        exact (Nat.div_lt_iff_lt_mul hL_pos).mpr (by simpa [mul_comm] using hn))))[n % L]'(by
        rw [hL _ (List.getElem_mem _)]
        exact Nat.mod_lt n hL_pos) := by
  induction ds generalizing n with
  | nil => simp at hn
  | cons d ds ih =>
    have hd_len : (g d).length = L := hL d List.mem_cons_self
    have hds_len : ∀ x ∈ ds, (g x).length = L := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    simp only [List.flatMap_cons]
    by_cases hnL : n < L
    · have hdiv : n / L = 0 := Nat.div_eq_of_lt hnL
      have hmod : n % L = n := Nat.mod_eq_of_lt hnL
      rw [List.getElem_append_left (by omega)]
      simp only [hdiv, hmod, List.getElem_cons_zero]
    · have hge : L ≤ n := Nat.not_lt.mp hnL
      have hn' : n - L < (ds.flatMap g).length := by
        simp only [List.flatMap_cons, List.length_append, hd_len] at hn
        omega
      rw [List.getElem_append_right (by omega)]
      simp only [hd_len]
      rw [ih hds_len hn']
      have hn_eq : n = (n - L) + L := (Nat.sub_add_cancel hge).symm
      have hdiv : n / L = (n - L) / L + 1 := by
        conv_lhs => rw [hn_eq]
        exact Nat.add_div_right (n - L) hL_pos
      have hmod : n % L = (n - L) % L := by
        conv_lhs => rw [hn_eq]
        exact Nat.add_mod_right (n - L) L
      simp only [hdiv, hmod, List.getElem_cons_succ]

private lemma finRange_eq_zero_cons_map {b : ℕ} (hb : 0 < b) :
    List.finRange b =
      ⟨0, hb⟩ :: (List.finRange (b - 1)).map (fun k : Fin (b - 1) ↦ ⟨k.1 + 1, by omega⟩) := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [Nat.sub_add_cancel hb]
  · cases i with
    | zero => simp
    | succ j => simp

/-- Length of the initial substitution word `substWord b m l S 0`. -/
@[simp, grind =]
theorem length_substWord_zero (b m l : ℕ) (S : List (Fin b) →₀ ℝ) :
    (substWord b m l S 0).length = b ^ l := by
  simp [substWord_zero_def]

/-- Length of the `t`-th substitution word `substWord b m l S t` is `b ^ (l + t)`. -/
theorem length_substWord (b m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) :
    (substWord b m l S t).length = b ^ (l + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [substWord_succ_def]
    have hunif : ∀ d ∈ List.finRange b,
        (if d.1 = 0 then substWord b m l S t
          else windowFun b m (firstDigitPart b S d) (substWord b m l S t)).length =
          b ^ (l + t) := by
      intro d _
      split_ifs <;> simp [ih]
    rw [flatMap_uniform_length _ _ (b ^ (l + t)) hunif, List.length_finRange,
      show l + (t + 1) = (l + t) + 1 by omega, pow_succ']

/-- Strict length growth of `substWord` at each step whenever `1 < b`. -/
theorem length_substWord_lt_succ {b : ℕ} (hb : 1 < b) (m l : ℕ) (S : List (Fin b) →₀ ℝ)
    (t : ℕ) :
    (substWord b m l S t).length < (substWord b m l S (t + 1)).length := by
  simp only [length_substWord]
  exact (Nat.pow_lt_pow_iff_right hb).mpr (Nat.lt_succ_self (l + t))

/-- Explicit concatenation form of `substWord b m l S (t + 1)`: `u_t` followed by the `b - 1`
window-transformed blocks `φ_{b,m,S_1}(u_t) ⋯ φ_{b,m,S_{b-1}}(u_t)`. -/
theorem substWord_succ {b : ℕ} (hb : 0 < b) (m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) :
    substWord b m l S (t + 1) =
      substWord b m l S t ++
        (List.finRange (b - 1)).flatMap (fun k : Fin (b - 1) ↦
          windowFun b m (firstDigitPart b S ⟨k.1 + 1, by omega⟩) (substWord b m l S t)) := by
  rw [substWord_succ_def, finRange_eq_zero_cons_map hb, List.flatMap_cons, List.flatMap_map]
  simp

/-- Concatenation form of `substWord b m l S (t + 1)` indexed over `(List.Ico 1 b).attach`. -/
theorem substWord_succ_Ico {b : ℕ} (hb : 0 < b) (m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) :
    substWord b m l S (t + 1) =
      substWord b m l S t ++
        (List.Ico 1 b).attach.flatMap (fun ⟨k, hk⟩ ↦
          windowFun b m (firstDigitPart b S ⟨k, (List.Ico.mem.mp hk).2⟩)
            (substWord b m l S t)) := by
  rw [substWord_succ hb m l S t]
  congr 1
  have hmap :
      (List.Ico 1 b).attach.map (fun ⟨k, hk⟩ ↦ (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin b)) =
        (List.finRange (b - 1)).map (fun k : Fin (b - 1) ↦ ⟨k.1 + 1, by omega⟩) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [List.Ico, Nat.add_comm]
  have h1 := List.flatMap_map
    (fun ⟨k, hk⟩ ↦ (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin b))
    (fun d : Fin b ↦ windowFun b m (firstDigitPart b S d) (substWord b m l S t))
    (List.Ico 1 b).attach
  have h2 := List.flatMap_map
    (fun k : Fin (b - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin b))
    (fun d : Fin b ↦ windowFun b m (firstDigitPart b S d) (substWord b m l S t))
    (List.finRange (b - 1))
  rw [← h2, ← hmap, h1]

/-- Each substitution word `substWord b m l S t` is a prefix of `substWord b m l S (t + 1)`. -/
theorem substWord_isPrefix {b : ℕ} (hb : 0 < b) (m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) :
    substWord b m l S t <+: substWord b m l S (t + 1) := by
  rw [substWord_succ hb]
  exact List.prefix_append _ _

/-- Every coordinate of `substWord b m l S t` agrees with `patternSeq b m S` whenever `1 < b`,
`S` is valid, and `maxWordLen S ≤ l`. -/
theorem getElem_substWord {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l) (t : ℕ)
    {n : ℕ} (hn : n < (substWord b m l S t).length) :
    (substWord b m l S t)[n] = patternSeq b m S n := by
  induction t generalizing n with
  | zero =>
    simp [substWord_zero_def]
  | succ t ih =>
    have hb_pos : 0 < b := zero_lt_one.trans hb
    let L := b ^ (l + t)
    have hL_pos : 0 < L := pow_pos hb_pos (l + t)
    let g : Fin b → List ℂ := fun d ↦
      if d.1 = 0 then substWord b m l S t
      else windowFun b m (firstDigitPart b S d) (substWord b m l S t)
    have hunif : ∀ d ∈ List.finRange b, (g d).length = L := by
      intro d _
      dsimp only [g]
      split_ifs <;> simp [length_substWord, L]
    have hn_flat : n < ((List.finRange b).flatMap g).length := by
      simpa only [substWord_succ_def] using hn
    have hget := getElem_flatMap_uniform (List.finRange b) g hL_pos hunif hn_flat
    change ((List.finRange b).flatMap g)[n]'hn_flat = patternSeq b m S n
    rw [hget]
    have hdiv_lt : n / L < b := by
      rw [flatMap_uniform_length _ _ L hunif, List.length_finRange] at hn_flat
      exact (Nat.div_lt_iff_lt_mul hL_pos).mpr hn_flat
    let d : Fin b := ⟨n / L, hdiv_lt⟩
    have hd_eq : (List.finRange b)[n / L]'(by simpa using hdiv_lt) = d := by
      simp [d]
    have hmod_lt : n % L < L := Nat.mod_lt n hL_pos
    have hmod_len : n % L < (substWord b m l S t).length := by
      simpa only [length_substWord] using hmod_lt
    have hn_decomp : d.1 * L + n % L = n := by
      dsimp only [d]
      rw [mul_comm]
      exact Nat.div_add_mod n L
    simp only [hd_eq, g]
    by_cases hd0 : d.1 = 0
    · simp only [hd0, ↓reduceIte]
      rw [ih hmod_len]
      rw [hd0, zero_mul, zero_add] at hn_decomp
      rw [hn_decomp]
    · simp only [hd0, ↓reduceIte]
      rw [getElem_windowFun b m (firstDigitPart b S d) (substWord b m l S t) hmod_len,
        length_substWord, ih hmod_len]
      have hM : maxWordLen S ≤ (l + t) + 1 := le_trans hl (by omega)
      rw [← patternSeq_mul_pow_add hb m hS hM d hmod_lt, hn_decomp]

/-- Every entry of `substWord b m l S t` lies on the complex unit circle. -/
theorem norm_mem_substWord (b m l : ℕ) (S : List (Fin b) →₀ ℝ) (t : ℕ) {z : ℂ}
    (hz : z ∈ substWord b m l S t) :
    ‖z‖ = 1 := by
  induction t generalizing z with
  | zero =>
    rw [substWord_zero_def, List.mem_ofFn] at hz
    rcases hz with ⟨j, rfl⟩
    exact norm_patternSeq b m S j.1
  | succ t ih =>
    rw [substWord_succ_def, List.mem_flatMap] at hz
    rcases hz with ⟨d, _, hzd⟩
    split_ifs at hzd
    · exact ih hzd
    · rw [List.mem_iff_getElem] at hzd
      rcases hzd with ⟨i, hi, rfl⟩
      have hi' : i < (substWord b m l S t).length := by simpa using hi
      rw [getElem_windowFun b m _ _ hi', norm_mul, norm_windowPhase,
        ih (List.getElem_mem hi'), mul_one]

/-- When `S` has integer weights, every entry of `substWord b m l S t` is an `m`-th root-of-unity
power `exp(2πi k / m)` for some `k : ℤ`. -/
theorem mem_substWord_of_int_weights {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (hint : ∀ w, ∃ k : ℤ, S w = k) (t : ℕ) {z : ℂ} (hz : z ∈ substWord b m l S t) :
    ∃ k : ℤ, z = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by
  rw [List.mem_iff_getElem] at hz
  rcases hz with ⟨n, hn, rfl⟩
  rw [getElem_substWord hb m hS hl t hn, patternSeq_def]
  choose kw hkw using hint
  refine ⟨∑ w ∈ S.support, kw w * (blockCount b w n : ℤ), ?_⟩
  have hdig : digitalSeq b S n = ↑(∑ w ∈ S.support, kw w * (blockCount b w n : ℤ)) := by
    rw [digitalSeq_def, Finsupp.sum]
    push_cast
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hkw w]
  rw [hdig, Complex.ofReal_intCast]

/-- Discrete stabilization of `substWord`: for each index `n : ℕ`, all sufficiently large prefix
words `substWord b m l S t` contain index `n` and agree there with `patternSeq b m S n`. -/
theorem eventually_getElem_substWord {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l) (n : ℕ) :
    ∀ᶠ t in Filter.atTop,
      ∃ hn : n < (substWord b m l S t).length,
        (substWord b m l S t)[n]'hn = patternSeq b m S n := by
  refine Filter.eventually_atTop.mpr ⟨n, fun t ht ↦ ?_⟩
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hn_lt : n < (substWord b m l S t).length := by
    rw [length_substWord]
    calc
      n ≤ t := ht
      _ < b ^ t := Nat.lt_pow_self hb
      _ ≤ b ^ (l + t) := Nat.pow_le_pow_right hb_pos (Nat.le_add_left t l)
  exact ⟨hn_lt, getElem_substWord hb m hS hl t hn_lt⟩

/-- Topological word-limit convergence of `substWord b m l S` to `patternSeq b m S` in the product
topology on `ℕ → ℂ`. -/
theorem tendsto_substWord {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l) :
    Filter.Tendsto (fun t : ℕ ↦ fun n : ℕ ↦ (substWord b m l S t).getD n 0)
      Filter.atTop (nhds (patternSeq b m S)) := by
  rw [tendsto_pi_nhds]
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_getElem_substWord hb m hS hl n] with t ⟨hn, hval⟩
  simp [List.getD, hn, hval]

/-- Generation of any valid generalized pattern sequence as the limit of finite prefix words under
proper window operators. -/
theorem exists_proper_window_substitution {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) :
    ∃ (S_part : Fin (b - 1) → (List (Fin b) →₀ ℝ)) (u : ℕ → List ℂ),
      (∀ k : Fin (b - 1), IsProperWeightedSet (S_part k)) ∧
      (u 0).length = b ^ maxWordLen S ∧
      (∀ t : ℕ, u (t + 1) =
        u t ++ (List.finRange (b - 1)).flatMap (fun k ↦ windowFun b m (S_part k) (u t))) ∧
      (∀ t : ℕ, ∀ z ∈ u t, ‖z‖ = 1) ∧
      (∀ n : ℕ, ∀ᶠ t in Filter.atTop,
        ∃ hn : n < (u t).length, (u t)[n]'hn = patternSeq b m S n) ∧
      Filter.Tendsto (fun t n ↦ (u t).getD n 0) Filter.atTop (nhds (patternSeq b m S)) := by
  refine ⟨fun k ↦ firstDigitPart b S ⟨k.1 + 1, by omega⟩, substWord b m (maxWordLen S) S,
    fun k ↦ isProperWeightedSet_firstDigitPart hS _,
    length_substWord_zero b m (maxWordLen S) S,
    substWord_succ (zero_lt_one.trans hb) m (maxWordLen S) S,
    fun t _ hz ↦ norm_mem_substWord b m (maxWordLen S) S t hz,
    eventually_getElem_substWord hb m hS le_rfl,
    tendsto_substWord hb m hS le_rfl⟩

/-! ### Arbitrary Aligned `b`-adic Block Phase Factorization -/

private lemma exists_unit_mul_patternSeq_mod {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (q : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ (t : ℕ) {k : ℕ}, k < b ^ t →
      patternSeq b m S (q * b ^ t + k) =
        ω * patternSeq b m S ((q % b ^ l) * b ^ t + k) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hql : q < b ^ l
    · refine ⟨1, norm_one, fun t k _ ↦ ?_⟩
      rw [Nat.mod_eq_of_lt hql, one_mul]
    · have hge : b ^ l ≤ q := Nat.not_lt.mp hql
      have hq_pos : 0 < q := lt_of_lt_of_le (pow_pos hb_pos l) hge
      let r_log := Nat.log b q
      have hpow_le_q : b ^ r_log ≤ q := Nat.pow_log_le_self b hq_pos.ne'
      have hq_lt_pow : q < b ^ (r_log + 1) := Nat.lt_pow_succ_log_self hb q
      have hl_le_log : l ≤ r_log :=
        Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hb).mp (lt_of_le_of_lt hge hq_lt_pow))
      let s := r_log - l
      have hls : l + s = r_log := Nat.add_sub_of_le hl_le_log
      have hpow_ls_pos : 0 < b ^ (l + s) := pow_pos hb_pos (l + s)
      let d_val := q / b ^ (l + s)
      let q' := q % b ^ (l + s)
      have hd_pos : 1 ≤ d_val :=
        (Nat.le_div_iff_mul_le hpow_ls_pos).mpr (by simpa [hls] using hpow_le_q)
      have hd_lt : d_val < b := by
        refine (Nat.div_lt_iff_lt_mul hpow_ls_pos).mpr ?_
        simpa [hls, pow_succ', mul_comm] using hq_lt_pow
      let d : Fin b := ⟨d_val, hd_lt⟩
      have hq_eq : q = d.1 * b ^ (l + s) + q' := by
        dsimp only [d, d_val, q']
        rw [mul_comm]
        exact (Nat.div_add_mod q (b ^ (l + s))).symm
      have hq'_lt_pow : q' < b ^ (l + s) := Nat.mod_lt q hpow_ls_pos
      have hq'_lt_q : q' < q := by
        have hmul_ge : b ^ (l + s) ≤ d.1 * b ^ (l + s) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (b ^ (l + s)) hd_pos
        omega
      have hmod_eq : q % b ^ l = q' % b ^ l := by
        rw [hq_eq, pow_add, show d.1 * (b ^ l * b ^ s) + q' = b ^ l * (d.1 * b ^ s) + q' by ring,
          Nat.mul_add_mod]
      rcases ih q' hq'_lt_q with ⟨ω', hω'_norm, hω'⟩
      let phase := windowPhase b m (firstDigitPart b S d) (b ^ l) (q' / b ^ s)
      refine ⟨phase * ω', by rw [norm_mul, norm_windowPhase, hω'_norm, mul_one], fun t k hk ↦ ?_⟩
      have hbt_pos : 0 < b ^ t := pow_pos hb_pos t
      have hrem_lt : q' * b ^ t + k < b ^ (l + s + t) := by
        rw [pow_add]
        calc
          q' * b ^ t + k < q' * b ^ t + b ^ t := Nat.add_lt_add_left hk _
          _ = (q' + 1) * b ^ t := by ring
          _ ≤ b ^ (l + s) * b ^ t := Nat.mul_le_mul_right _ hq'_lt_pow
      have hdiv_st : (q' * b ^ t + k) / b ^ (s + t) = q' / b ^ s := by
        rw [pow_add, mul_comm (b ^ s) (b ^ t), ← Nat.div_div_eq_div_mul,
          mul_comm q' (b ^ t), Nat.mul_add_div hbt_pos, Nat.div_eq_of_lt hk, add_zero]
      have hn_eq : q * b ^ t + k = d.1 * b ^ (l + s + t) + (q' * b ^ t + k) := by
        rw [hq_eq, pow_add]
        ring
      rw [hn_eq, patternSeq_mul_pow_add hb m hS (le_trans hl (by omega)) d hrem_lt,
        show l + s + t = l + (s + t) by omega,
        windowPhase_pow_add_of_maxWordLen_le hb m
          (le_trans (maxWordLen_firstDigitPart_le b S d) hl) (s + t) (q' * b ^ t + k),
        hdiv_st, hω' t hk, hmod_eq, mul_assoc]

/-- Explicit aligned `b`-adic block phase identity: for `maxWordLen S ≤ l` and any `q, t : ℕ` and
`k < b ^ t`, shifting the block index `q` to `q % b ^ l` multiplies `patternSeq` by the constant
unit-modulus factor `patternSeq b m S q * (patternSeq b m S (q % b ^ l))⁻¹`. -/
theorem patternSeq_mul_pow_add_mod {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (q t : ℕ) {k : ℕ} (hk : k < b ^ t) :
    patternSeq b m S (q * b ^ t + k) =
      (patternSeq b m S q * (patternSeq b m S (q % b ^ l))⁻¹) *
        patternSeq b m S ((q % b ^ l) * b ^ t + k) := by
  rcases exists_unit_mul_patternSeq_mod hb m hS hl q with ⟨ω, _, hω⟩
  have h0 : patternSeq b m S q = ω * patternSeq b m S (q % b ^ l) := by
    simpa using hω 0 (show 0 < b ^ 0 by simp)
  have hne : patternSeq b m S (q % b ^ l) ≠ 0 := by
    intro hz
    have hn := norm_patternSeq b m S (q % b ^ l)
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hω_eq : ω = patternSeq b m S q * (patternSeq b m S (q % b ^ l))⁻¹ := by
    rw [h0, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [← hω_eq]
  exact hω t hk

/-- Every aligned `b ^ t`-block starting at `q * b ^ t` differs from the canonical block at
`(q % b ^ l) * b ^ t` by a single unit-modulus complex phase `ω`. -/
theorem exists_norm_eq_one_patternSeq_mul_pow_add {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (t q : ℕ) :
    ∃ (ω : ℂ) (j : Fin (b ^ l)), ‖ω‖ = 1 ∧ j.1 = q % b ^ l ∧
      ∀ {k : ℕ}, k < b ^ t →
        patternSeq b m S (q * b ^ t + k) = ω * patternSeq b m S (j.1 * b ^ t + k) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  refine ⟨patternSeq b m S q * (patternSeq b m S (q % b ^ l))⁻¹,
    ⟨q % b ^ l, Nat.mod_lt q (pow_pos hb_pos l)⟩, ?_, rfl,
    fun hk ↦ patternSeq_mul_pow_add_mod hb m hS hl q t hk⟩
  rw [norm_mul, norm_inv, norm_patternSeq, norm_patternSeq, inv_one, mul_one]

/-- Block-sum factorization over `[q * b ^ t, (q + 1) * b ^ t)` in terms of the canonical
representative block `[ (q % b ^ l) * b ^ t, (q % b ^ l + 1) * b ^ t )`. -/
theorem sum_Ico_patternSeq_eq_mul_block {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (t q : ℕ) :
    (∑ n ∈ Finset.Ico (q * b ^ t) ((q + 1) * b ^ t), patternSeq b m S n) =
      (patternSeq b m S q * (patternSeq b m S (q % b ^ l))⁻¹) *
        ∑ n ∈ Finset.Ico ((q % b ^ l) * b ^ t) ((q % b ^ l + 1) * b ^ t),
          patternSeq b m S n := by
  have hsub₁ : (q + 1) * b ^ t - q * b ^ t = b ^ t := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  have hsub₂ : (q % b ^ l + 1) * b ^ t - (q % b ^ l) * b ^ t = b ^ t := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, hsub₁, hsub₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact patternSeq_mul_pow_add_mod hb m hS hl q t (Finset.mem_range.mp hk)

/-- Norm invariance of aligned `b ^ t`-block sums modulo `b ^ l`: the norm of the sum of
`patternSeq b m S` over `[q * b ^ t, (q + 1) * b ^ t)` depends only on `q % b ^ l`. -/
theorem norm_sum_Ico_patternSeq_eq_mod {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) {l : ℕ} (hl : maxWordLen S ≤ l)
    (t q : ℕ) :
    ‖∑ n ∈ Finset.Ico (q * b ^ t) ((q + 1) * b ^ t), patternSeq b m S n‖ =
      ‖∑ n ∈ Finset.Ico ((q % b ^ l) * b ^ t) ((q % b ^ l + 1) * b ^ t),
        patternSeq b m S n‖ := by
  rw [sum_Ico_patternSeq_eq_mul_block hb m hS hl t q, norm_mul, norm_mul, norm_inv,
    norm_patternSeq, norm_patternSeq, inv_one, mul_one, one_mul]

/-! ### Base-`3` Leading-Zero Substitution Example (`002`) -/

private lemma sum_filter_ne_zero_fin3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin 3 ↦ (d : ℕ) ≠ 0), f d = f 1 + f 2 := by
  have hset : Finset.univ.filter (fun d : Fin 3 ↦ (d : ℕ) ≠ 0) = ({1, 2} : Finset (Fin 3)) := by
    decide
  rw [hset, Finset.sum_pair (by decide)]

/-- First leading-zero reduction step for `002` in base `3`:
`e_{3,002}(n) = e_{3,02}(n) - e_{3,102}(n) - e_{3,202}(n)`. -/
theorem blockCount_three_002_step1 (n : ℕ) :
    (blockCount 3 ([0, 0, 2] : List (Fin 3)) n : ℤ) =
      (blockCount 3 [0, 2] n : ℤ) - (blockCount 3 [1, 0, 2] n : ℤ) -
        (blockCount 3 [2, 0, 2] n : ℤ) := by
  have hv : IsNonAllZeroWord ([0, 2] : List (Fin 3)) := ⟨2, by simp, by decide⟩
  have h := blockCount_zero_cons (b := 3) (by decide) hv n
  rw [sum_filter_ne_zero_fin3] at h
  change (blockCount 3 ([0, 0, 2] : List (Fin 3)) n : ℤ) = _ at h
  linarith

/-- Complete proper-word block-counting decomposition for `002` in base `3`:
`e_{3,002}(n) = e_{3,2}(n) - e_{3,12}(n) - e_{3,22}(n) - e_{3,102}(n) - e_{3,202}(n)`. -/
theorem blockCount_three_002 (n : ℕ) :
    (blockCount 3 ([0, 0, 2] : List (Fin 3)) n : ℤ) =
      (blockCount 3 [2] n : ℤ) - (blockCount 3 [1, 2] n : ℤ) -
        (blockCount 3 [2, 2] n : ℤ) - (blockCount 3 [1, 0, 2] n : ℤ) -
        (blockCount 3 [2, 0, 2] n : ℤ) := by
  have hv : IsNonAllZeroWord ([2] : List (Fin 3)) := ⟨2, by simp, by decide⟩
  have h02 := blockCount_zero_cons (b := 3) (by decide) hv n
  rw [sum_filter_ne_zero_fin3] at h02
  change (blockCount 3 ([0, 2] : List (Fin 3)) n : ℤ) = _ at h02
  have h002 := blockCount_three_002_step1 n
  linarith

/-- Multiplicative factorization of `wordPatternSeq 3 3 [0, 0, 2]` into proper-word pattern
sequences. -/
theorem wordPatternSeq_three_002 (n : ℕ) :
    wordPatternSeq 3 3 ([0, 0, 2] : List (Fin 3)) n =
      wordPatternSeq 3 3 [2] n *
        (wordPatternSeq 3 3 [1, 2] n * wordPatternSeq 3 3 [2, 2] n *
          wordPatternSeq 3 3 [1, 0, 2] n * wordPatternSeq 3 3 [2, 0, 2] n)⁻¹ := by
  simp only [wordPatternSeq_def, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  have h := congrArg (Int.cast (R := ℂ)) (blockCount_three_002 n)
  push_cast at h
  rw [h]
  ring

/-- First-digit `1` proper weighted set `P` for `002` in base `3`, assigning weight `-1` to
`[1, 2]` and `[1, 0, 2]` and `0` elsewhere. -/
noncomputable def example3SetP : List (Fin 3) →₀ ℝ :=
  Finsupp.single [1, 2] (-1) + Finsupp.single [1, 0, 2] (-1)

/-- Unfolding formula for `example3SetP`. -/
theorem example3SetP_def :
    example3SetP =
      Finsupp.single ([1, 2] : List (Fin 3)) (-1) + Finsupp.single [1, 0, 2] (-1) := rfl

/-- Pointwise evaluation of `example3SetP`. -/
@[simp, grind =]
theorem example3SetP_apply (w : List (Fin 3)) :
    example3SetP w = if w = [1, 2] ∨ w = [1, 0, 2] then -1 else 0 := by
  rw [example3SetP_def, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : w = [1, 2]
  · subst h1; simp
  · by_cases h2 : w = [1, 0, 2]
    · subst h2; simp
    · have h1' : ([1, 2] : List (Fin 3)) ≠ w := Ne.symm h1
      have h2' : ([1, 0, 2] : List (Fin 3)) ≠ w := Ne.symm h2
      simp [h1, h2, h1', h2']

/-- First-digit `2` proper weighted set `Q` for `002` in base `3`, assigning weight `1` to `[2]`,
`-1` to `[2, 2]` and `[2, 0, 2]`, and `0` elsewhere. -/
noncomputable def example3SetQ : List (Fin 3) →₀ ℝ :=
  Finsupp.single [2] 1 + Finsupp.single [2, 2] (-1) + Finsupp.single [2, 0, 2] (-1)

/-- Unfolding formula for `example3SetQ`. -/
theorem example3SetQ_def :
    example3SetQ =
      Finsupp.single ([2] : List (Fin 3)) 1 + Finsupp.single [2, 2] (-1) +
        Finsupp.single [2, 0, 2] (-1) := rfl

/-- Pointwise evaluation of `example3SetQ`. -/
@[simp, grind =]
theorem example3SetQ_apply (w : List (Fin 3)) :
    example3SetQ w =
      if w = [2] then 1 else if w = [2, 2] ∨ w = [2, 0, 2] then -1 else 0 := by
  rw [example3SetQ_def, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : w = [2]
  · subst h1; simp
  · by_cases h2 : w = [2, 2]
    · subst h2; simp
    · by_cases h3 : w = [2, 0, 2]
      · subst h3; simp
      · have h1' : ([2] : List (Fin 3)) ≠ w := Ne.symm h1
        have h2' : ([2, 2] : List (Fin 3)) ≠ w := Ne.symm h2
        have h3' : ([2, 0, 2] : List (Fin 3)) ≠ w := Ne.symm h3
        simp [h1, h2, h3, h1', h2', h3']

/-- `example3SetP` is a proper weighted set. -/
theorem isProperWeightedSet_example3SetP : IsProperWeightedSet example3SetP :=
  (isProperWeightedSet_single (by simp) (-1)).add (isProperWeightedSet_single (by simp) (-1))

/-- `example3SetQ` is a proper weighted set. -/
theorem isProperWeightedSet_example3SetQ : IsProperWeightedSet example3SetQ :=
  ((isProperWeightedSet_single (by simp) 1).add (isProperWeightedSet_single (by simp) (-1))).add
    (isProperWeightedSet_single (by simp) (-1))

private lemma properize_three_002 :
    properize 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) = example3SetP + example3SetQ := by
  rw [properize_single, one_smul, properizeWord_cons, ite_eq_right (by simp),
    properizeWord_cons, ite_eq_right (by simp), properizeWord_cons, ite_eq_left (by decide),
    sum_filter_ne_zero_fin3, sum_filter_ne_zero_fin3, example3SetP_def, example3SetQ_def]
  ext w
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> ring

/-- The digit-`1` proper component of `Finsupp.single [0, 0, 2] 1` in base `3` is `example3SetP`. -/
theorem firstDigitPart_three_002_one :
    firstDigitPart 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) 1 = example3SetP := by
  ext w
  rw [firstDigitPart_apply, properize_three_002, Finsupp.add_apply, example3SetP_apply,
    example3SetQ_apply]
  by_cases h1 : w = [1, 2]
  · subst h1; simp
  · by_cases h2 : w = [1, 0, 2]
    · subst h2; simp
    · by_cases h3 : w = [2]
      · subst h3; simp
      · by_cases h4 : w = [2, 2]
        · subst h4; simp
        · by_cases h5 : w = [2, 0, 2]
          · subst h5; simp
          · simp [h1, h2, h3, h4, h5]

/-- The digit-`2` proper component of `Finsupp.single [0, 0, 2] 1` in base `3` is `example3SetQ`. -/
theorem firstDigitPart_three_002_two :
    firstDigitPart 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) 2 = example3SetQ := by
  ext w
  rw [firstDigitPart_apply, properize_three_002, Finsupp.add_apply, example3SetP_apply,
    example3SetQ_apply]
  by_cases h1 : w = [2]
  · subst h1; simp
  · by_cases h2 : w = [2, 2]
    · subst h2; simp
    · by_cases h3 : w = [2, 0, 2]
      · subst h3; simp
      · by_cases h4 : w = [1, 2]
        · subst h4; simp
        · by_cases h5 : w = [1, 0, 2]
          · subst h5; simp
          · simp [h1, h2, h3, h4, h5]

/-- Initial substitution word of length `27` for `(a_{3,3,002}(n))_{n ∈ ℕ}`:
`u_0 = (a_{3,3,002}(0), …, a_{3,3,002}(26))`. -/
theorem substWord_three_002_zero :
    substWord 3 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) 0 =
      List.ofFn (fun j : Fin 27 ↦ wordPatternSeq 3 3 [0, 0, 2] j.1) := by
  rw [substWord_zero_def]
  simp only [patternSeq_single_one]
  rfl

/-- Substitution recurrence `u_{t+1} = u_t φ_{3,3,P}(u_t) φ_{3,3,Q}(u_t)` for
`u_t = substWord 3 3 3 (Finsupp.single [0, 0, 2] 1) t`. -/
theorem substWord_three_002_succ (t : ℕ) :
    substWord 3 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) (t + 1) =
      substWord 3 3 3 (Finsupp.single [0, 0, 2] 1) t ++
        windowFun 3 3 example3SetP (substWord 3 3 3 (Finsupp.single [0, 0, 2] 1) t) ++
        windowFun 3 3 example3SetQ (substWord 3 3 3 (Finsupp.single [0, 0, 2] 1) t) := by
  have hfin : List.finRange (3 - 1) = ([0, 1] : List (Fin (3 - 1))) := by decide
  rw [substWord_succ (by decide) 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) t, hfin]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero, zero_add,
    Fin.val_one, Nat.reduceAdd, List.append_assoc]
  change _ ++ (windowFun 3 3 (firstDigitPart 3 (Finsupp.single [0, 0, 2] 1) 1) _ ++
      windowFun 3 3 (firstDigitPart 3 (Finsupp.single [0, 0, 2] 1) 2) _) = _
  rw [firstDigitPart_three_002_one, firstDigitPart_three_002_two]

/-- Every coordinate of the base-`3` substitution word `u_t` for `002` agrees with
`wordPatternSeq 3 3 [0, 0, 2]`. -/
theorem getElem_substWord_three_002 (t : ℕ) {n : ℕ}
    (hn : n < (substWord 3 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) t).length) :
    (substWord 3 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) t)[n] =
      wordPatternSeq 3 3 [0, 0, 2] n := by
  have hvalid : IsValidWeightedSet (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) :=
    isValidWeightedSet_single ⟨2, by simp, by decide⟩ 1
  have hlen : maxWordLen (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) ≤ 3 :=
    maxWordLen_single_le [0, 0, 2] 1
  rw [getElem_substWord (by decide) 3 hvalid hlen t hn, patternSeq_single_one]

/-- Convergence of the base-`3` window-substitution words `u_t` for `002` to
`wordPatternSeq 3 3 [0, 0, 2]`. -/
theorem tendsto_substWord_three_002 :
    Filter.Tendsto
      (fun t : ℕ ↦ fun n : ℕ ↦
        (substWord 3 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) t).getD n 0)
      Filter.atTop (nhds (wordPatternSeq 3 3 [0, 0, 2])) := by
  have hvalid : IsValidWeightedSet (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) :=
    isValidWeightedSet_single ⟨2, by simp, by decide⟩ 1
  have hlen : maxWordLen (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) ≤ 3 :=
    maxWordLen_single_le [0, 0, 2] 1
  have hseq : patternSeq 3 3 (Finsupp.single ([0, 0, 2] : List (Fin 3)) 1) =
      wordPatternSeq 3 3 [0, 0, 2] := by
    ext n; exact patternSeq_single_one 3 3 [0, 0, 2] n
  rw [← hseq]
  exact tendsto_substWord (by decide) 3 hvalid hlen

end

end GeneralizedPatternSequence
