module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Letter frequency vs factor
   frequency in pure morphic words", arXiv:2405.18696, https://arxiv.org/abs/2405.18696, DOI:
   https://doi.org/10.1016/j.aam.2024.102834. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorFrequency
public import Papers.arxiv_2405_18696.BoundedDominantCase
public import Papers.arxiv_2405_18696.LetterFrequencySums
public import Papers.arxiv_2405_18696.PreimageEstimates

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

/-!
# Main Theorem, Repaired Corollary, and Intended-Domain Witnesses

This module completes the formalization of Shuo Li, *Letter frequency vs factor frequency in pure
morphic words* (`factorfrequency.tex`, `arXiv:2405.18696`), uniting
the positive unbounded-frequency regime (`0 < unboundedLetterFreqSum φ w`, i.e., $\alpha < 1$) and
the bounded-dominant regime ($\alpha = 1$) into the main theorem, stating the repaired corollary
under `0 < unboundedLetterFreqSum φ w`, and exhibiting concrete intended-domain witnesses across
all three $\alpha$-regimes ($\alpha = 1$, $\alpha = 0$, and $0 < \alpha < 1$) together with the
$\alpha = 1$ corollary counterexample.

## Main declarations

* `Papers.arxiv_2405_18696.pureMorphicWith_hasFactorFrequency`,
  `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency`:
  main theorem showing that if every letter in a pure morphic word `w` over a finite alphabet has
  an ordinary factor frequency, then every finite word `v` has an ordinary factor frequency in `w`.
* `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency_asymptoticFreq`,
  `Papers.arxiv_2405_18696.pureMorphic_hasWordFrequency_asymptoticFreq`:
  convergence of both window and canonical prefix word frequencies (`InfiniteWord.HasWordFrequency`)
  to `asymptoticFreq w v`.
* `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq`,
  `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq`:
  repaired corollary showing that when `0 < unboundedLetterFreqSum φ w` ($\alpha < 1$),
  `approxFactorFreq φ w v M` converges to `asymptoticFreq w v` and its `Filter.limUnder` agrees
  with that of `wordFrequency v (infSlice w 0 m)`.
* `Papers.arxiv_2405_18696.zeroOneOmegaHom`, `Papers.arxiv_2405_18696.zeroOneOmegaWord`,
  `Papers.arxiv_2405_18696.zeroOneOmegaWord_isPureMorphicWith`,
  `Papers.arxiv_2405_18696.zeroOneOmegaWord_unbounded_bounded`,
  `Papers.arxiv_2405_18696.zeroOneOmegaWord_letter_frequencies`,
  `Papers.arxiv_2405_18696.zeroOneOmegaWord_all_factors_have_frequency`,
  `Papers.arxiv_2405_18696.errata_corollary_zero_unbounded_freq`:
  $\alpha = 1$ witness ($0 1^\omega$) and counterexample showing that the corollary fails when
  `unboundedLetterFreqSum φ w = 0`.
* `Papers.arxiv_2405_18696.fibonacciHom`,
  `Papers.arxiv_2405_18696.fibonacciWord_isPureMorphicWith`,
  `Papers.arxiv_2405_18696.fibonacciWord_unbounded_all`,
  `Papers.arxiv_2405_18696.fibonacciWord_letter_frequencies`,
  `Papers.arxiv_2405_18696.fibonacciWord_boundedFreqSum_zero`,
  `Papers.arxiv_2405_18696.fibonacciWord_corollary_applies`:
  $\alpha = 0$ witness on `List.fibonacciWord`.
* `Papers.arxiv_2405_18696.altMixedHom`, `Papers.arxiv_2405_18696.altMixedWord`,
  `Papers.arxiv_2405_18696.altMixedWord_isPureMorphicWith`,
  `Papers.arxiv_2405_18696.altMixedWord_unbounded_bounded`,
  `Papers.arxiv_2405_18696.altMixedWord_letter_frequencies`,
  `Papers.arxiv_2405_18696.altMixedWord_boundedFreqSum_half`,
  `Papers.arxiv_2405_18696.altMixedWord_corollary_applies`:
  $0 < \alpha < 1$ witness ($\alpha = 1/2$) on the alternating word `0, 1, 0, 1, ...`.

## Source correspondence

Formalizes the main theorem and corollary of `factorfrequency.tex`:
* `\label{main}`: `Papers.arxiv_2405_18696.pureMorphicWith_hasFactorFrequency`,
  `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency`,
  `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency_asymptoticFreq`,
  `Papers.arxiv_2405_18696.pureMorphic_hasWordFrequency_asymptoticFreq`.
* Corollary (lines 238–241, `\label{eq23}`–`\label{lim}`):
  `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq`,
  `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq`.

## Formalization Notes

* In `factorfrequency.tex` (Section 3, Corollary, lines 238–241),
  the equality $\lim_{m \to \infty} |w[1,m]|_v / m = \lim_{M \to \infty} C_{v,M}$ omits the
  assumption $\alpha < 1$ (`0 < unboundedLetterFreqSum φ w`), under which the denominator
  $\sum_{a \in A_U(\varphi)} |\varphi^M(a)| \alpha_a$ of $C_{v,M}$ is positive. On the pure
  morphic binary word $0 1^\omega$ (`Papers.arxiv_2405_18696.zeroOneOmegaWord`) generated by
  $0 \mapsto 01$, $1 \mapsto 1$ (`Papers.arxiv_2405_18696.zeroOneOmegaHom`), we have $\alpha = 1$
  (`unboundedLetterFreqSum = 0`), so the denominator of `approxFactorFreq` vanishes identically
  (evaluating to `0` under totalized division) whereas `asymptoticFreq zeroOneOmegaWord [true] = 1`;
  this discrepancy is witnessed by
  `Papers.arxiv_2405_18696.errata_corollary_zero_unbounded_freq`. Both
  `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq` and
  `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq` include the
  explicit hypothesis `0 < unboundedLetterFreqSum φ w`.
-/

public section

namespace Papers.arxiv_2405_18696

open Filter InfiniteWord PaperLib.InfiniteWord

/-! ### 1. Main Theorem and Repaired Corollary -/

section MainTheoremAndCorollary

/-- If `w` is a pure morphic word generated by `φ` over a finite alphabet `A` and every letter
in `A` has an ordinary factor frequency in `w`, then every finite word `v : List A` has an
ordinary factor frequency in `w`. -/
theorem pureMorphicWith_hasFactorFrequency {A : Type*} [Finite A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) (v : List A) :
    ∃ r : ℝ, HasFactorFrequency w v r := by
  by_cases hunb : 0 < unboundedLetterFreqSum φ w
  · have hφ : FreeMonoid.IsNonErasing φ := (isPureMorphicWith_iff.mp hw).1
    exact exists_factorFrequency_of_unboundedFreq_pos hφ (hw.subst_eq_self hφ) hlet hunb v
  · have h0 : unboundedLetterFreqSum φ w = 0 :=
      le_antisymm (not_lt.mp hunb) (unboundedLetterFreqSum_nonneg hlet)
    exact exists_factorFrequency_of_unboundedFreq_zero hw
      ((unboundedLetterFreqSum_eq_zero_iff hlet).mp h0) v

/-- For any pure morphic word `w` over a finite alphabet `A`, if the ordinary frequencies of all
letters in `w` exist, then the ordinary factor frequency of every finite word `v : List A`
exists as well. -/
theorem pureMorphic_hasFactorFrequency {A : Type*} {w : ℕ → A}
    (hw : IsNonErasingPureMorphic w) (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (v : List A) : ∃ r : ℝ, HasFactorFrequency w v r := by
  have : Finite A := hw.finite
  obtain ⟨_, φ, hφ⟩ := isNonErasingPureMorphic_iff.mp hw
  exact pureMorphicWith_hasFactorFrequency hφ hlet v

/-- Under the hypotheses of `pureMorphic_hasFactorFrequency`, every finite word `v` has ordinary
factor frequency equal to `asymptoticFreq w v`. -/
theorem pureMorphic_hasFactorFrequency_asymptoticFreq {A : Type*} {w : ℕ → A}
    (hw : IsNonErasingPureMorphic w) (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (v : List A) : HasFactorFrequency w v (asymptoticFreq w v) :=
  hasFactorFrequency_asymptoticFreq (pureMorphic_hasFactorFrequency hw hlet v)

/-- Under the hypotheses of `pureMorphic_hasFactorFrequency`, every finite word `v` has canonical
prefix word frequency `InfiniteWord.HasWordFrequency w v (asymptoticFreq w v)`. -/
theorem pureMorphic_hasWordFrequency_asymptoticFreq {A : Type*} [DecidableEq A] {w : ℕ → A}
    (hw : IsNonErasingPureMorphic w) (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (v : List A) : HasWordFrequency w v (asymptoticFreq w v) :=
  (hasFactorFrequency_iff_hasWordFrequency w v (asymptoticFreq w v)).mp
    (pureMorphic_hasFactorFrequency_asymptoticFreq hw hlet v)

/-- Repaired corollary for any non-erasing fixed point `subst φ hφ w = w` over a finite alphabet
`A` where every letter has a factor frequency and `0 < unboundedLetterFreqSum φ w`: both the
empirical prefix-occurrence frequencies `wordFrequency v (infSlice w 0 m)` and the approximants
`approxFactorFreq φ w v M` converge to `asymptoticFreq w v`, so their `Filter.limUnder` limits
coincide. -/
theorem pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq {A : Type*} [Finite A]
    [DecidableEq A] {w : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : FreeMonoid.IsNonErasing φ) (hfix : subst φ hφ w = w)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) (v : List A) :
    Filter.Tendsto (fun m : ℕ ↦ wordFrequency v (infSlice w 0 m))
        Filter.atTop (nhds (asymptoticFreq w v)) ∧
      Filter.Tendsto (fun M : ℕ ↦ approxFactorFreq φ w v M)
        Filter.atTop (nhds (asymptoticFreq w v)) ∧
      Filter.limUnder Filter.atTop (fun m : ℕ ↦ wordFrequency v (infSlice w 0 m)) =
        Filter.limUnder Filter.atTop (fun M : ℕ ↦ approxFactorFreq φ w v M) := by
  have hfreq := hasFactorFrequency_asymptoticFreq
    (exists_factorFrequency_of_unboundedFreq_pos hφ hfix hlet hunb v)
  have h1 : Filter.Tendsto (fun m : ℕ ↦ wordFrequency v (infSlice w 0 m))
      Filter.atTop (nhds (asymptoticFreq w v)) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (hasFactorFrequency_iff.mp hfreq).sub (tendsto_windowFrequency_sub_wordFrequency v w)
  have h2 : Filter.Tendsto (fun M : ℕ ↦ approxFactorFreq φ w v M)
      Filter.atTop (nhds (asymptoticFreq w v)) :=
    tendsto_approxFactorFreq_of_unboundedFreq_pos hφ hfix hlet hunb v
  exact ⟨h1, h2, h1.limUnder_eq.trans h2.limUnder_eq.symm⟩

/-- Repaired corollary for a pure morphic word `IsPureMorphicWith w φ` over a finite alphabet `A`
where every letter has a factor frequency and `0 < unboundedLetterFreqSum φ w`: both
`wordFrequency v (infSlice w 0 m)` and `approxFactorFreq φ w v M` converge to
`asymptoticFreq w v`, and their `Filter.limUnder` limits coincide. -/
theorem pureMorphicWith_tendsto_approxFactorFreq {A : Type*} [Finite A] [DecidableEq A]
    {w : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) (v : List A) :
    Filter.Tendsto (fun m : ℕ ↦ wordFrequency v (infSlice w 0 m))
        Filter.atTop (nhds (asymptoticFreq w v)) ∧
      Filter.Tendsto (fun M : ℕ ↦ approxFactorFreq φ w v M)
        Filter.atTop (nhds (asymptoticFreq w v)) ∧
      Filter.limUnder Filter.atTop (fun m : ℕ ↦ wordFrequency v (infSlice w 0 m)) =
        Filter.limUnder Filter.atTop (fun M : ℕ ↦ approxFactorFreq φ w v M) := by
  have hφ : FreeMonoid.IsNonErasing φ := (isPureMorphicWith_iff.mp hw).1
  exact pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq hφ (hw.subst_eq_self hφ)
    hlet hunb v

end MainTheoremAndCorollary

/-! ### 2. Witness for α = 1 and Corollary Counterexample (0 1^ω) -/

section ZeroOneOmegaWitness

/-- Binary endomorphism `false ↦ [false, true]`, `true ↦ [true]` generating `0 1^ω`. -/
def zeroOneOmegaHom : FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true] else [false, true])

/-- Definitional expansion of `Papers.arxiv_2405_18696.zeroOneOmegaHom`. -/
theorem zeroOneOmegaHom_def :
    zeroOneOmegaHom =
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true] else [false, true]) := (rfl)

/-- Evaluation of `zeroOneOmegaHom` on a letter generator. -/
@[simp, grind =]
theorem zeroOneOmegaHom_of (b : Bool) :
    zeroOneOmegaHom (FreeMonoid.of b) =
      FreeMonoid.ofList (if b then [true] else [false, true]) := (rfl)

/-- The eventually constant binary word `0 1^ω` (`false` at `0`, `true` for `0 < i`). -/
def zeroOneOmegaWord : ℕ → Bool := fun i ↦ decide (0 < i)

/-- Definitional expansion of `Papers.arxiv_2405_18696.zeroOneOmegaWord`. -/
theorem zeroOneOmegaWord_def : zeroOneOmegaWord = fun i ↦ decide (0 < i) := (rfl)

/-- Pointwise evaluation of `zeroOneOmegaWord`. -/
@[simp, grind =]
theorem zeroOneOmegaWord_apply (i : ℕ) : zeroOneOmegaWord i = decide (0 < i) := (rfl)

/-- `zeroOneOmegaWord` is pure morphic generated by `zeroOneOmegaHom`. -/
theorem zeroOneOmegaWord_isPureMorphicWith :
    IsPureMorphicWith zeroOneOmegaWord zeroOneOmegaHom :=
  zeroOneOmega_isPureMorphic.1

/-- Under `zeroOneOmegaHom`, `false` is unbounded and `true` is bounded. -/
theorem zeroOneOmegaWord_unbounded_bounded :
    FreeMonoid.IsUnboundedLetter zeroOneOmegaHom false ∧
      FreeMonoid.IsBoundedLetter zeroOneOmegaHom true :=
  ⟨zeroOneOmega_isPureMorphic.2.1, zeroOneOmega_isPureMorphic.2.2⟩

private lemma infSlice_zeroOneOmegaWord_succ (k : ℕ) :
    infSlice zeroOneOmegaWord 0 (k + 1) = false :: List.replicate k true := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [getElem_infSlice, Nat.zero_add]
  cases i with
  | zero => simp
  | succ j => simp

/-- The letter frequencies in `zeroOneOmegaWord` exist with `0` for `false` and `1` for `true`. -/
theorem zeroOneOmegaWord_letter_frequencies :
    HasFactorFrequency zeroOneOmegaWord [false] 0 ∧
      HasFactorFrequency zeroOneOmegaWord [true] 1 := by
  have hf_eq : ∀ᶠ n : ℕ in Filter.atTop,
      windowFrequency [false] zeroOneOmegaWord n = 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k, windowFrequency_def, windowOccCount_singleton,
      wordOccurrenceCount_singleton, infSlice_zeroOneOmegaWord_succ]
    have hc : (false :: List.replicate k true).count false = 1 := by
      rw [List.count_cons, List.count_eq_zero.mpr (by simp)]
      rfl
    rw [hc]
    simp
  have ht_eq : ∀ᶠ n : ℕ in Filter.atTop,
      windowFrequency [true] zeroOneOmegaWord n = 1 - 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k, windowFrequency_def, windowOccCount_singleton,
      wordOccurrenceCount_singleton, infSlice_zeroOneOmegaWord_succ]
    have hc : (false :: List.replicate k true).count true = k := by simp
    rw [hc]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp [hk1]
    ring
  refine ⟨?_, ?_⟩
  · rw [hasFactorFrequency_iff]
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' (hf_eq.mono fun _ h ↦ h.symm)
  · rw [hasFactorFrequency_iff]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hlim.congr' (ht_eq.mono fun _ h ↦ h.symm)

/-- Every finite binary factor has an ordinary factor frequency in `zeroOneOmegaWord`. -/
theorem zeroOneOmegaWord_all_factors_have_frequency (v : List Bool) :
    ∃ r : ℝ, HasFactorFrequency zeroOneOmegaWord v r :=
  pureMorphicWith_hasFactorFrequency zeroOneOmegaWord_isPureMorphicWith
    (fun a ↦ Bool.casesOn a ⟨0, zeroOneOmegaWord_letter_frequencies.1⟩
      ⟨1, zeroOneOmegaWord_letter_frequencies.2⟩) v

/-- Counterexample showing that the unguarded corollary fails when `unboundedLetterFreqSum = 0`:
on `zeroOneOmegaWord` (`0 1^ω`) with `zeroOneOmegaHom`, all letter frequencies exist,
`boundedLetterFreqSum = 1`, `unboundedLetterFreqSum = 0`, `approxFactorFreq ... [true] M = 0` for
every `M`, `asymptoticFreq zeroOneOmegaWord [true] = 1`, and the two `Filter.limUnder` values
differ (`1 ≠ 0`). -/
theorem errata_corollary_zero_unbounded_freq :
    IsPureMorphicWith zeroOneOmegaWord zeroOneOmegaHom ∧
      (∀ a : Bool, ∃ r : ℝ, HasFactorFrequency zeroOneOmegaWord [a] r) ∧
      boundedLetterFreqSum zeroOneOmegaHom zeroOneOmegaWord = 1 ∧
      unboundedLetterFreqSum zeroOneOmegaHom zeroOneOmegaWord = 0 ∧
      (∀ M : ℕ, approxFactorFreq zeroOneOmegaHom zeroOneOmegaWord [true] M = 0) ∧
      asymptoticFreq zeroOneOmegaWord [true] = 1 ∧
      Filter.limUnder Filter.atTop
          (fun m : ℕ ↦ wordFrequency [true] (infSlice zeroOneOmegaWord 0 m)) ≠
        Filter.limUnder Filter.atTop
          (fun M : ℕ ↦ approxFactorFreq zeroOneOmegaHom zeroOneOmegaWord [true] M) := by
  have hlet : ∀ a : Bool, ∃ r : ℝ, HasFactorFrequency zeroOneOmegaWord [a] r := fun a ↦
    Bool.casesOn a ⟨0, zeroOneOmegaWord_letter_frequencies.1⟩
      ⟨1, zeroOneOmegaWord_letter_frequencies.2⟩
  have hunb_fn : ∀ a : Bool, FreeMonoid.IsUnboundedLetter zeroOneOmegaHom a →
      HasFactorFrequency zeroOneOmegaWord [a] 0 := fun a ha ↦ by
    cases a with
    | false => exact zeroOneOmegaWord_letter_frequencies.1
    | true =>
      exfalso
      rw [FreeMonoid.isUnboundedLetter_def] at ha
      exact ha zeroOneOmegaWord_unbounded_bounded.2
  have happrox : ∀ M : ℕ, approxFactorFreq zeroOneOmegaHom zeroOneOmegaWord [true] M = 0 :=
    approxFactorFreq_eq_zero_of_unboundedFreq_zero hunb_fn [true]
  have hlim_word : Filter.limUnder Filter.atTop
      (fun m : ℕ ↦ wordFrequency [true] (infSlice zeroOneOmegaWord 0 m)) = 1 := by
    have ht : Filter.Tendsto
        (fun m : ℕ ↦ wordFrequency [true] (infSlice zeroOneOmegaWord 0 m))
        Filter.atTop (nhds 1) := by
      simpa only [sub_sub_cancel, sub_zero] using
        (hasFactorFrequency_iff.mp zeroOneOmegaWord_letter_frequencies.2).sub
          (tendsto_windowFrequency_sub_wordFrequency [true] zeroOneOmegaWord)
    exact ht.limUnder_eq
  have hlim_approx : Filter.limUnder Filter.atTop
      (fun M : ℕ ↦ approxFactorFreq zeroOneOmegaHom zeroOneOmegaWord [true] M) = 0 :=
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun M ↦ (happrox M).symm).limUnder_eq
  refine ⟨zeroOneOmegaWord_isPureMorphicWith, hlet,
    (boundedLetterFreqSum_eq_one_iff hlet).mpr hunb_fn,
    (unboundedLetterFreqSum_eq_zero_iff hlet).mpr hunb_fn,
    happrox,
    asymptoticFreq_eq_of_hasFactorFrequency zeroOneOmegaWord_letter_frequencies.2, ?_⟩
  rw [hlim_word, hlim_approx]
  exact one_ne_zero

end ZeroOneOmegaWitness

/-! ### 3. Witness for α = 0 (Fibonacci Word) -/

section FibonacciWitness

/-- The Fibonacci endomorphism on `FreeMonoid Bool`: `false ↦ [false, true]`, `true ↦ [false]`. -/
def fibonacciHom : FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true])

/-- Definitional expansion of `Papers.arxiv_2405_18696.fibonacciHom`. -/
theorem fibonacciHom_def :
    fibonacciHom =
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true]) := (rfl)

/-- Evaluation of `fibonacciHom` on a letter generator. -/
@[simp, grind =]
theorem fibonacciHom_of (b : Bool) :
    fibonacciHom (FreeMonoid.of b) =
      FreeMonoid.ofList (if b then [false] else [false, true]) := (rfl)

/-- `List.fibonacciWord` is pure morphic generated by `fibonacciHom`. -/
theorem fibonacciWord_isPureMorphicWith :
    IsPureMorphicWith List.fibonacciWord fibonacciHom :=
  fibonacciWord_isPureMorphic.1

/-- Every letter in `Bool` is unbounded under `fibonacciHom`. -/
theorem fibonacciWord_unbounded_all : ∀ a : Bool, FreeMonoid.IsUnboundedLetter fibonacciHom a :=
  fun a ↦ Bool.casesOn a fibonacciWord_isPureMorphic.2.1 fibonacciWord_isPureMorphic.2.2

/-- The letter frequencies of `List.fibonacciWord` are `1 - 1 / Real.goldenRatio` for `true` and
`1 / Real.goldenRatio` for `false`. -/
theorem fibonacciWord_letter_frequencies :
    HasFactorFrequency List.fibonacciWord [true] (1 - 1 / Real.goldenRatio) ∧
      HasFactorFrequency List.fibonacciWord [false] (1 / Real.goldenRatio) := by
  have htrue_count : ∀ N : ℕ,
      windowOccCount [true] List.fibonacciWord N =
        ((Finset.range N).filter (fun i ↦ List.fibonacciWord i = true)).card := fun N ↦ by
    rw [windowOccCount_def]
    congr 1; ext i; simp
  have htrue : HasFactorFrequency List.fibonacciWord [true] (1 - 1 / Real.goldenRatio) := by
    rw [hasFactorFrequency_iff]
    refine List.tendsto_fibonacciWord_density.congr fun N ↦ ?_
    rw [windowFrequency_def, htrue_count N]
  refine ⟨htrue, ?_⟩
  rw [hasFactorFrequency_iff]
  have hfalse_tend : Filter.Tendsto
      (fun N : ℕ ↦ 1 - windowFrequency [true] List.fibonacciWord N)
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hasFactorFrequency_iff.mp htrue)
    simpa only [sub_sub_cancel] using hsub
  refine hfalse_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : windowOccCount [false] List.fibonacciWord N +
      windowOccCount [true] List.fibonacciWord N = N := by
    rw [windowOccCount_singleton, windowOccCount_singleton, wordOccurrenceCount_singleton,
      wordOccurrenceCount_singleton]
    have hcount : ∀ l : List Bool, l.count false + l.count true = l.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons b l ih => cases b <;> simp <;> omega
    exact (hcount _).trans (length_infSlice _ _ _)
  rw [windowFrequency_def, windowFrequency_def]
  have hcast : (windowOccCount [false] List.fibonacciWord N : ℝ) +
      (windowOccCount [true] List.fibonacciWord N : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  field_simp [hN_pos.ne']
  linarith

/-- For `List.fibonacciWord` under `fibonacciHom`, the bounded letter frequency sum is `0` and
the unbounded letter frequency sum is `1`. -/
theorem fibonacciWord_boundedFreqSum_zero :
    boundedLetterFreqSum fibonacciHom List.fibonacciWord = 0 ∧
      unboundedLetterFreqSum fibonacciHom List.fibonacciWord = 1 := by
  classical
  let _ : Fintype Bool := inferInstance
  have hbd : boundedLetterFreqSum fibonacciHom List.fibonacciWord = 0 := by
    rw [boundedLetterFreqSum_eq_sum]
    have hemp : Finset.univ.filter
        (fun a : Bool ↦ FreeMonoid.IsBoundedLetter fibonacciHom a) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have ha := fibonacciWord_unbounded_all a
      rw [FreeMonoid.isUnboundedLetter_def] at ha
      exact ha
    rw [hemp, Finset.sum_empty]
  have hlet : ∀ a : Bool, ∃ r : ℝ, HasFactorFrequency List.fibonacciWord [a] r := fun a ↦
    Bool.casesOn a ⟨1 / Real.goldenRatio, fibonacciWord_letter_frequencies.2⟩
      ⟨1 - 1 / Real.goldenRatio, fibonacciWord_letter_frequencies.1⟩
  have hsum := boundedLetterFreqSum_add_unbounded_eq_one (φ := fibonacciHom) hlet
  exact ⟨hbd, by linarith⟩

/-- The repaired corollary applies directly to `List.fibonacciWord` and `fibonacciHom`. -/
theorem fibonacciWord_corollary_applies (v : List Bool) :
    Filter.Tendsto (fun m : ℕ ↦ wordFrequency v (infSlice List.fibonacciWord 0 m))
        Filter.atTop (nhds (asymptoticFreq List.fibonacciWord v)) ∧
      Filter.Tendsto (fun M : ℕ ↦ approxFactorFreq fibonacciHom List.fibonacciWord v M)
        Filter.atTop (nhds (asymptoticFreq List.fibonacciWord v)) ∧
      Filter.limUnder Filter.atTop
          (fun m : ℕ ↦ wordFrequency v (infSlice List.fibonacciWord 0 m)) =
        Filter.limUnder Filter.atTop
          (fun M : ℕ ↦ approxFactorFreq fibonacciHom List.fibonacciWord v M) :=
  pureMorphicWith_tendsto_approxFactorFreq fibonacciWord_isPureMorphicWith
    (fun a ↦ Bool.casesOn a ⟨1 / Real.goldenRatio, fibonacciWord_letter_frequencies.2⟩
      ⟨1 - 1 / Real.goldenRatio, fibonacciWord_letter_frequencies.1⟩)
    (by rw [fibonacciWord_boundedFreqSum_zero.2]; exact zero_lt_one) v

end FibonacciWitness

/-! ### 4. Witness for 0 < α < 1 (Alternating Mixed-Regime Word) -/

section AltMixedWitness

/-- Binary endomorphism `false ↦ [false, true, false]`, `true ↦ [true]` for the mixed
regime $0 < \alpha < 1$. -/
def altMixedHom : FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true] else [false, true, false])

/-- Definitional expansion of `Papers.arxiv_2405_18696.altMixedHom`. -/
theorem altMixedHom_def :
    altMixedHom =
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true] else [false, true, false]) :=
  (rfl)

/-- Evaluation of `altMixedHom` on a letter generator. -/
@[simp, grind =]
theorem altMixedHom_of (b : Bool) :
    altMixedHom (FreeMonoid.of b) =
      FreeMonoid.ofList (if b then [true] else [false, true, false]) := (rfl)

/-- The alternating binary word `0, 1, 0, 1, ...` (`false` at even indices, `true` at odd
indices). -/
def altMixedWord : ℕ → Bool := fun i ↦ decide (i % 2 = 1)

/-- Definitional expansion of `Papers.arxiv_2405_18696.altMixedWord`. -/
theorem altMixedWord_def : altMixedWord = fun i ↦ decide (i % 2 = 1) := (rfl)

/-- Pointwise evaluation of `altMixedWord`. -/
@[simp, grind =]
theorem altMixedWord_apply (i : ℕ) : altMixedWord i = decide (i % 2 = 1) := (rfl)

private lemma altMixedHom_infSlice_odd (k : ℕ) :
    (altMixedHom (FreeMonoid.ofList (infSlice altMixedWord 0 (2 * k + 1)))).toList =
      infSlice altMixedWord 0 (4 * k + 3) := by
  induction k with
  | zero =>
    have h1 : infSlice altMixedWord 0 1 = [false] := by simp
    have h3 : infSlice altMixedWord 0 3 = [false, true, false] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [getElem_infSlice, Nat.zero_add]
      rw [length_infSlice] at hi
      interval_cases i <;> rfl
    rw [Nat.mul_zero, Nat.zero_add, h1, h3]
    simp
  | succ k ih =>
    have hsplit_in : infSlice altMixedWord 0 (2 * (k + 1) + 1) =
        infSlice altMixedWord 0 (2 * k + 1) ++ [true, false] := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, infSlice_add, Nat.zero_add]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [getElem_infSlice]
      rw [length_infSlice] at hi
      interval_cases i <;> simp [Nat.add_mod]
    have hsplit_out : infSlice altMixedWord 0 (4 * (k + 1) + 3) =
        infSlice altMixedWord 0 (4 * k + 3) ++ [true, false, true, false] := by
      rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, infSlice_add, Nat.zero_add]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [getElem_infSlice]
      rw [length_infSlice] at hi
      interval_cases i
      · simp [show (4 * k + 3 + 0) % 2 = 1 by omega]
      · simp [show (4 * k + 3 + 1) % 2 = 0 by omega]
      · simp [show (4 * k + 3 + 2) % 2 = 1 by omega]
      · simp [show (4 * k + 3 + 3) % 2 = 0 by omega]
    rw [hsplit_in, FreeMonoid.ofList_append, map_mul, FreeMonoid.toList_mul, ih, hsplit_out]
    congr 1

private lemma altMixedHom_iterate_false (n : ℕ) :
    (altMixedHom^[n] (FreeMonoid.of false)).toList = infSlice altMixedWord 0 (2 ^ (n + 1) - 1) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, FreeMonoid.toList_of]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [getElem_infSlice, Nat.zero_add]
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hlen : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    have hlen' : 2 ^ (n + 1 + 1) - 1 = 4 * (2 ^ n - 1) + 3 := by rw [pow_succ, pow_succ]; omega
    rw [Function.iterate_succ_apply', ← FreeMonoid.ofList_toList (altMixedHom^[n] _), ih, hlen,
      altMixedHom_infSlice_odd, hlen']

/-- `altMixedWord` is pure morphic generated by `altMixedHom`. -/
theorem altMixedWord_isPureMorphicWith :
    IsPureMorphicWith altMixedWord altMixedHom := by
  have hφ : FreeMonoid.IsNonErasing altMixedHom :=
    FreeMonoid.isNonErasing_iff_length_pos.mpr fun b ↦ by cases b <;> simp
  have hb : altMixedHom (FreeMonoid.of false) =
      FreeMonoid.of false * FreeMonoid.ofList [true, false] := rfl
  rw [isPureMorphicWith_iff]
  refine ⟨hφ, false, [true, false], by simp, hb, fun n ↦ ?_⟩
  rw [altMixedHom_iterate_false n, length_infSlice]

/-- Under `altMixedHom`, `false` is unbounded and `true` is bounded. -/
theorem altMixedWord_unbounded_bounded :
    FreeMonoid.IsUnboundedLetter altMixedHom false ∧
      FreeMonoid.IsBoundedLetter altMixedHom true := by
  have hφ := (isPureMorphicWith_iff.mp altMixedWord_isPureMorphicWith).1
  have hb : altMixedHom (FreeMonoid.of false) =
      FreeMonoid.of false * FreeMonoid.ofList [true, false] := rfl
  have htrue : ∀ k : ℕ, altMixedHom^[k] (FreeMonoid.of true) = FreeMonoid.of true := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  refine ⟨isUnboundedLetter_of_prolongable hφ (by simp) hb,
    FreeMonoid.isBoundedLetter_iff.mpr ⟨1, fun k ↦ by rw [htrue k]; simp⟩⟩

private lemma altMixedWord_counts_bounds (n : ℕ) :
    (n ≤ 2 * (infSlice altMixedWord 0 n).count false ∧
      2 * (infSlice altMixedWord 0 n).count false ≤ n + 1) ∧
    (n ≤ 2 * (infSlice altMixedWord 0 n).count true + 1 ∧
      2 * (infSlice altMixedWord 0 n).count true ≤ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have h1 : infSlice altMixedWord 0 1 = [false] := by simp
      rw [h1]; simp
    | k + 2 =>
      have hk := ih k (by omega)
      have hsplit : infSlice altMixedWord 0 (k + 2) =
          infSlice altMixedWord 0 k ++ [altMixedWord k, altMixedWord (k + 1)] := by
        rw [infSlice_add, Nat.zero_add]
        congr 1
      rw [hsplit, List.count_append, List.count_append]
      rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
      · have hk0 : altMixedWord k = false := by simp [hpar]
        have hk1 : altMixedWord (k + 1) = true := by simp [Nat.add_mod, hpar]
        rw [hk0, hk1]
        have hc_f : ([false, true] : List Bool).count false = 1 := by decide
        have hc_t : ([false, true] : List Bool).count true = 1 := by decide
        rw [hc_f, hc_t]
        omega
      · have hk0 : altMixedWord k = true := by simp [hpar]
        have hk1 : altMixedWord (k + 1) = false := by simp [Nat.add_mod, hpar]
        rw [hk0, hk1]
        have hc_f : ([true, false] : List Bool).count false = 1 := by decide
        have hc_t : ([true, false] : List Bool).count true = 1 := by decide
        rw [hc_f, hc_t]
        omega

/-- Both letters `false` and `true` have ordinary factor frequency `1 / 2` in `altMixedWord`. -/
theorem altMixedWord_letter_frequencies :
    HasFactorFrequency altMixedWord [false] (1 / 2) ∧
      HasFactorFrequency altMixedWord [true] (1 / 2) := by
  have hhalf_add : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 + (1 / 2 : ℝ) * (1 / (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
  have hhalf_sub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (1 / 2 : ℝ) * (1 / (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  refine ⟨?_, ?_⟩
  · rw [hasFactorFrequency_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf_add ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbd : (n : ℝ) ≤ 2 * ((infSlice altMixedWord 0 n).count false : ℝ) := by
        exact_mod_cast (altMixedWord_counts_bounds n).1.1
      rw [windowFrequency_def, windowOccCount_singleton, wordOccurrenceCount_singleton,
        le_div_iff₀ hn_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbd : 2 * ((infSlice altMixedWord 0 n).count false : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (altMixedWord_counts_bounds n).1.2
      rw [windowFrequency_def, windowOccCount_singleton, wordOccurrenceCount_singleton,
        div_le_iff₀ hn_pos]
      have hid : ((1 : ℝ) / 2 + (1 / 2 : ℝ) * (1 / (n : ℝ))) * (n : ℝ) = ((n : ℝ) + 1) / 2 := by
        field_simp [hn_pos.ne']
      linarith
  · rw [hasFactorFrequency_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf_sub tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbd : (n : ℝ) ≤ 2 * ((infSlice altMixedWord 0 n).count true : ℝ) + 1 := by
        exact_mod_cast (altMixedWord_counts_bounds n).2.1
      rw [windowFrequency_def, windowOccCount_singleton, wordOccurrenceCount_singleton,
        le_div_iff₀ hn_pos]
      have hid : ((1 : ℝ) / 2 - (1 / 2 : ℝ) * (1 / (n : ℝ))) * (n : ℝ) = ((n : ℝ) - 1) / 2 := by
        field_simp [hn_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbd : 2 * ((infSlice altMixedWord 0 n).count true : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (altMixedWord_counts_bounds n).2.2
      rw [windowFrequency_def, windowOccCount_singleton, wordOccurrenceCount_singleton,
        div_le_iff₀ hn_pos]
      linarith

/-- For `altMixedWord` under `altMixedHom`, both `boundedLetterFreqSum` and
`unboundedLetterFreqSum` equal `1 / 2`. -/
theorem altMixedWord_boundedFreqSum_half :
    boundedLetterFreqSum altMixedHom altMixedWord = 1 / 2 ∧
      unboundedLetterFreqSum altMixedHom altMixedWord = 1 / 2 := by
  classical
  let _ : Fintype Bool := inferInstance
  have hfilt : Finset.univ.filter (fun a : Bool ↦ FreeMonoid.IsBoundedLetter altMixedHom a) =
      {true} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases a with
    | false =>
      have hf := altMixedWord_unbounded_bounded.1
      rw [FreeMonoid.isUnboundedLetter_def] at hf
      simp only [Bool.false_eq_true, iff_false]
      exact hf
    | true =>
      simp only [iff_true]
      exact altMixedWord_unbounded_bounded.2
  have hbd : boundedLetterFreqSum altMixedHom altMixedWord = 1 / 2 := by
    rw [boundedLetterFreqSum_eq_sum, hfilt, Finset.sum_singleton]
    exact asymptoticFreq_eq_of_hasFactorFrequency altMixedWord_letter_frequencies.2
  have hlet : ∀ a : Bool, ∃ r : ℝ, HasFactorFrequency altMixedWord [a] r := fun a ↦
    Bool.casesOn a ⟨1 / 2, altMixedWord_letter_frequencies.1⟩
      ⟨1 / 2, altMixedWord_letter_frequencies.2⟩
  have hsum := boundedLetterFreqSum_add_unbounded_eq_one (φ := altMixedHom) hlet
  exact ⟨hbd, by linarith⟩

/-- The repaired corollary applies directly to `altMixedWord` and `altMixedHom`. -/
theorem altMixedWord_corollary_applies (v : List Bool) :
    Filter.Tendsto (fun m : ℕ ↦ wordFrequency v (infSlice altMixedWord 0 m))
        Filter.atTop (nhds (asymptoticFreq altMixedWord v)) ∧
      Filter.Tendsto (fun M : ℕ ↦ approxFactorFreq altMixedHom altMixedWord v M)
        Filter.atTop (nhds (asymptoticFreq altMixedWord v)) ∧
      Filter.limUnder Filter.atTop (fun m : ℕ ↦ wordFrequency v (infSlice altMixedWord 0 m)) =
        Filter.limUnder Filter.atTop
          (fun M : ℕ ↦ approxFactorFreq altMixedHom altMixedWord v M) :=
  pureMorphicWith_tendsto_approxFactorFreq altMixedWord_isPureMorphicWith
    (fun a ↦ Bool.casesOn a ⟨1 / 2, altMixedWord_letter_frequencies.1⟩
      ⟨1 / 2, altMixedWord_letter_frequencies.2⟩)
    (by rw [altMixedWord_boundedFreqSum_half.2]; norm_num) v

end AltMixedWitness

end Papers.arxiv_2405_18696
