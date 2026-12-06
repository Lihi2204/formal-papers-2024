module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco-Javier Soto, Ana I. Gómez,
   Domingo Gómez-Pérez, "Generating gaussian pseudorandom noise with binary sequences",
   arXiv:2404.02251 (v1), https://arxiv.org/abs/2404.02251. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Definitions for Pseudorandom Gaussian Sequences, Gold Codes, and LFSRs

This module formalizes the core definitions from Sections 2 and 3 of
Soto--Gómez--Gómez-Pérez, *Generating gaussian pseudorandom noise with binary sequences*
(`arXiv:2404.02251v1`):

1. **Combined correlation measure (`combinedCorrelation`, `maxCombinedCorrelation`)**:
   $\theta_k(s, N)$ from Definition 1 (Eq. (1)),
   together with nonnegativity, upper-bound attainment, and vanishing for $k > N$.
2. **Block-normalized Gaussian sequence (`blockGaussianSeq`)**:
   $S(i) = M^{-1/2} \sum_{n=1}^M s(n + iM)$ from Eq. (5).
3. **Finite-field trace character and Gold codes (`goldTraceChar`, `goldCode`)**:
   the $\mathbb{F}_{2^n} \to \mathbb{F}_2$ trace additive character
   $\psi(x) = (-1)^{\mathrm{Tr}(x)}$ (bridged to `Algebra.trace (ZMod 2) F` and
   `FiniteField.traceAddChar 2 F`) and Gold codes $s(i) = \psi(\alpha^i + \alpha^{i(2^r + 1)})$
   from Definition 2 (Eq. (7)).
4. **Maximum-length LFSRs and Tausworthe map (`lfsrStep`, `lfsrOut`, `tauswortheMap`)**:
   register transition $T$, output stream $\mathrm{out}(T^j(\vec{e}_0))$ from Definition 3,
   and the $B$-bit dyadic Tausworthe map
   $\varphi : \mathbb{F}_2^B \to [0, 1)$ from Section 3.

## Main declarations

- `Papers.arxiv_2404_02251.combinedCorrelation`,
  `Papers.arxiv_2404_02251.maxCombinedCorrelation`
- `Papers.arxiv_2404_02251.blockGaussianSeq`
- `Papers.arxiv_2404_02251.goldTraceChar`,
  `Papers.arxiv_2404_02251.goldCode`
- `Papers.arxiv_2404_02251.lfsrStep`,
  `Papers.arxiv_2404_02251.lfsrOut`,
  `Papers.arxiv_2404_02251.tauswortheMap`

## Source correspondence

`arXiv:2404.02251v1`:
- Section 2, Definition 1 (Eq. (1)): `combinedCorrelation`, `maxCombinedCorrelation`.
- Section 2, Eq. (5): `blockGaussianSeq`.
- Section 2.1, Definition 2 (Eq. (7)): `goldTraceChar`, `goldCode`,
  `algebraMap_trace_zmod_two_eq_sum_Icc`.
- Section 3, Definition 3: `lfsrStep`, `lfsrOut`.
- Section 3, Tausworthe map: `tauswortheMap`.

## Formalization notes

None in the definitions themselves; the repaired hypotheses and counterexamples for Theorems 1,
2, and 3 Part 2 are documented in `README.md#formalization-notes` and proved in `Moments.lean`
and `GoldCodesPeak.lean`.
-/

public section

namespace Papers.arxiv_2404_02251

open Finset Polynomial

/-! ### 1. Combined Correlation Measure -/

section CombinedCorrelation

/-- The **combined correlation measure of order `k`** of a sequence `s : ℕ → ℝ` over window
`[1, N]`: `θ_k(s, N) = sup_{L, D, T} |∑ i ∈ Icc 1 T, ∏ j, s (L * i + d j)|`, over `1 ≤ L`,
`T ≤ N`, `0 ≤ d 0 < ... < d (k - 1) < N`, and `L * i + d j ∈ {1, ..., N}` for every `1 ≤ i ≤ T`
and `j : Fin k`. Evaluates to `0` when `N < k`. -/
@[expose] noncomputable def combinedCorrelation (s : ℕ → ℝ) (N k : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L ∧ T ≤ N ∧ StrictMono d ∧
    (∀ j : Fin k, d j < N) ∧
    (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) ∧
    v = |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| }

/-- Defining equation for `combinedCorrelation`. -/
theorem combinedCorrelation_def (s : ℕ → ℝ) (N k : ℕ) :
    combinedCorrelation s N k =
      sSup { v : ℝ | ∃ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L ∧ T ≤ N ∧ StrictMono d ∧
        (∀ j : Fin k, d j < N) ∧
        (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) ∧
        v = |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| } :=
  rfl

private lemma bddAbove_combinedCorrelationSet (s : ℕ → ℝ) (N k : ℕ) :
    BddAbove { v : ℝ | ∃ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L ∧ T ≤ N ∧ StrictMono d ∧
      (∀ j : Fin k, d j < N) ∧
      (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) ∧
      v = |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| } := by
  by_cases hN : 1 ≤ N
  · set M : ℝ := (Icc 1 N).sup' (nonempty_Icc.mpr hN) (fun m ↦ |s m|)
    have hM_nn : 0 ≤ M :=
      (abs_nonneg (s 1)).trans (le_sup' (fun m ↦ |s m|) (mem_Icc.mpr ⟨le_rfl, hN⟩))
    refine ⟨(N : ℝ) * M ^ k, ?_⟩
    rintro v ⟨L, T, d, _, hTN, _, _, hrange, rfl⟩
    have hterm : ∀ i ∈ Icc 1 T, |∏ j : Fin k, s (L * i + d j)| ≤ M ^ k := fun i hi ↦ by
      rw [abs_prod]
      have hsub : ∀ t : Finset (Fin k),
          (∏ j ∈ t, |s (L * i + d j)|) ≤ M ^ t.card := fun t ↦ by
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (le_sup' (fun m ↦ |s m|) (mem_Icc.mpr (hrange i hi a))) ih
            (prod_nonneg fun _ _ ↦ abs_nonneg _) hM_nn
      simpa using hsub univ
    calc |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)|
        ≤ ∑ i ∈ Icc 1 T, |∏ j : Fin k, s (L * i + d j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Icc 1 T, M ^ k := sum_le_sum hterm
      _ = (T : ℝ) * M ^ k := by simp [Nat.card_Icc]
      _ ≤ (N : ℝ) * M ^ k := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTN) (pow_nonneg hM_nn k)
  · refine ⟨0, ?_⟩
    rintro v ⟨_, T, _, _, hTN, _, _, _, rfl⟩
    have hT0 : T = 0 := by omega
    subst hT0
    simp

/-- `combinedCorrelation s N k` is always nonnegative. -/
theorem combinedCorrelation_nonneg (s : ℕ → ℝ) (N k : ℕ) : 0 ≤ combinedCorrelation s N k := by
  rw [combinedCorrelation_def]
  by_cases hkN : k ≤ N
  · refine le_csSup (bddAbove_combinedCorrelationSet s N k) ?_
    refine ⟨1, 0, Fin.val, le_rfl, Nat.zero_le N, ?_, fun j ↦ lt_of_lt_of_le j.isLt hkN, ?_, ?_⟩
    · intro a b hab; exact hab
    · intro i hi; simp at hi
    · simp
  · have hempty : { v : ℝ | ∃ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L ∧ T ≤ N ∧ StrictMono d ∧
        (∀ j : Fin k, d j < N) ∧
        (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) ∧
        v = |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, d, _, _, hd_mono, hd_lt, _, _⟩
      have hcard : k ≤ N := by
        calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
          _ = ((Finset.univ : Finset (Fin k)).image d).card :=
              (card_image_of_injective _ hd_mono.injective).symm
          _ ≤ (Finset.range N).card :=
              card_le_card (Finset.image_subset_iff.mpr fun j _ ↦ mem_range.mpr (hd_lt j))
          _ = N := card_range N
      omega
    rw [hempty, Real.sSup_empty]

/-- Any admissible tuple `(L, T, d)` yields a correlation sum bounded by
`combinedCorrelation s N k`. -/
theorem abs_sum_prod_le_combinedCorrelation (s : ℕ → ℝ) {N k L T : ℕ} {d : Fin k → ℕ}
    (hL : 1 ≤ L) (hTN : T ≤ N) (hd_mono : StrictMono d) (hd_lt : ∀ j : Fin k, d j < N)
    (hrange : ∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) :
    |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| ≤ combinedCorrelation s N k := by
  rw [combinedCorrelation_def]
  exact le_csSup (bddAbove_combinedCorrelationSet s N k)
    ⟨L, T, d, hL, hTN, hd_mono, hd_lt, hrange, rfl⟩

/-- When `N < k`, there are no strictly increasing `k`-tuples in `{0, ..., N - 1}`, so
`combinedCorrelation s N k = 0`. -/
theorem combinedCorrelation_eq_zero_of_lt (s : ℕ → ℝ) {N k : ℕ} (hNk : N < k) :
    combinedCorrelation s N k = 0 := by
  rw [combinedCorrelation_def]
  have hempty : { v : ℝ | ∃ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L ∧ T ≤ N ∧ StrictMono d ∧
      (∀ j : Fin k, d j < N) ∧
      (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) ∧
      v = |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, d, _, _, hd_mono, hd_lt, _, _⟩
    have hcard : k ≤ N := by
      calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
        _ = ((Finset.univ : Finset (Fin k)).image d).card :=
            (card_image_of_injective _ hd_mono.injective).symm
        _ ≤ (Finset.range N).card :=
            card_le_card (Finset.image_subset_iff.mpr fun j _ ↦ mem_range.mpr (hd_lt j))
        _ = N := card_range N
    omega
  rw [hempty, Real.sSup_empty]

/-- Upper bound criterion for `combinedCorrelation s N k`: if `0 ≤ B` and every admissible tuple
`(L, T, d)` has `|∑ i ∈ Icc 1 T, ∏ j, s (L * i + d j)| ≤ B`, then
`combinedCorrelation s N k ≤ B`. -/
theorem combinedCorrelation_le {s : ℕ → ℝ} {N k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (L T : ℕ) (d : Fin k → ℕ), 1 ≤ L → T ≤ N → StrictMono d →
      (∀ j : Fin k, d j < N) →
      (∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ L * i + d j ∧ L * i + d j ≤ N) →
      |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (L * i + d j)| ≤ B) :
    combinedCorrelation s N k ≤ B := by
  by_cases hkN : k ≤ N
  · rw [combinedCorrelation_def]
    refine csSup_le ⟨0, 1, 0, Fin.val, le_rfl, Nat.zero_le N, fun _ _ h ↦ h,
      fun j ↦ lt_of_lt_of_le j.isLt hkN, fun _ hi ↦ by simp at hi, by simp⟩ ?_
    rintro v ⟨L, T, d, hL, hTN, hd_mono, hd_lt, hrange, rfl⟩
    exact hbound L T d hL hTN hd_mono hd_lt hrange
  · rw [combinedCorrelation_eq_zero_of_lt s (Nat.lt_of_not_le hkN)]
    exact hB

end CombinedCorrelation

/-! ### 2. Maximum Combined Correlation up to Order `k` -/

section MaxCombinedCorrelation

/-- Maximum combined correlation $\max_{1 \le r \le k} \theta_r(s, N)$ of a sequence
`s : ℕ → ℝ` over window `[1, N]`, returning `0` when `k = 0`. -/
@[expose] noncomputable def maxCombinedCorrelation (s : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    (Icc 1 k).sup' (nonempty_Icc.mpr hk) fun r ↦ combinedCorrelation s N r
  else 0

/-- Defining equation for `maxCombinedCorrelation`. -/
theorem maxCombinedCorrelation_def (s : ℕ → ℝ) (N k : ℕ) :
    maxCombinedCorrelation s N k =
      if hk : 1 ≤ k then
        (Icc 1 k).sup' (nonempty_Icc.mpr hk) fun r ↦ combinedCorrelation s N r
      else 0 :=
  rfl

@[simp]
theorem maxCombinedCorrelation_zero (s : ℕ → ℝ) (N : ℕ) :
    maxCombinedCorrelation s N 0 = 0 := by
  simp [maxCombinedCorrelation_def]

theorem maxCombinedCorrelation_eq_sup' (s : ℕ → ℝ) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    maxCombinedCorrelation s N k =
      (Icc 1 k).sup' (nonempty_Icc.mpr hk) fun r ↦ combinedCorrelation s N r := by
  simp [maxCombinedCorrelation_def, hk]

theorem maxCombinedCorrelation_nonneg (s : ℕ → ℝ) (N k : ℕ) :
    0 ≤ maxCombinedCorrelation s N k := by
  by_cases hk : 1 ≤ k
  · rw [maxCombinedCorrelation_eq_sup' s N hk]
    exact (combinedCorrelation_nonneg s N 1).trans
      (le_sup' (fun r ↦ combinedCorrelation s N r) (mem_Icc.mpr ⟨le_rfl, hk⟩))
  · simp [maxCombinedCorrelation_def, hk]

theorem combinedCorrelation_le_maxCombinedCorrelation (s : ℕ → ℝ) (N : ℕ) {r k : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    combinedCorrelation s N r ≤ maxCombinedCorrelation s N k := by
  rw [maxCombinedCorrelation_eq_sup' s N (hr1.trans hrk)]
  exact le_sup' (fun t ↦ combinedCorrelation s N t) (mem_Icc.mpr ⟨hr1, hrk⟩)

theorem maxCombinedCorrelation_le {s : ℕ → ℝ} {N k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Icc 1 k, combinedCorrelation s N r ≤ B) :
    maxCombinedCorrelation s N k ≤ B := by
  by_cases hk : 1 ≤ k
  · rw [maxCombinedCorrelation_eq_sup' s N hk]
    exact sup'_le _ _ fun r hr ↦ hbound r hr
  · simp [maxCombinedCorrelation_def, hk, hB]

end MaxCombinedCorrelation

/-! ### 3. Block-Normalized Gaussian Sequence -/

section BlockGaussianSeq

/-- Block-normalized sequence $S(i) = M^{-1/2} \sum_{n=1}^M s(n + iM)$ obtained by averaging
contiguous `M`-element blocks of `s`. -/
@[expose] noncomputable def blockGaussianSeq (s : ℕ → ℝ) (M : ℕ) (i : ℕ) : ℝ :=
  (Real.sqrt M)⁻¹ * ∑ n ∈ Icc 1 M, s (n + i * M)

/-- Defining equation for `blockGaussianSeq`. -/
theorem blockGaussianSeq_def (s : ℕ → ℝ) (M i : ℕ) :
    blockGaussianSeq s M i = (Real.sqrt M)⁻¹ * ∑ n ∈ Icc 1 M, s (n + i * M) :=
  rfl

/-- Expresses `blockGaussianSeq s M i` in `Real.rpow` form
$M^{-1/2} \sum_{n=1}^M s(n + iM)$. -/
theorem blockGaussianSeq_eq_rpow (s : ℕ → ℝ) (M i : ℕ) :
    blockGaussianSeq s M i = (M : ℝ) ^ (-(1 : ℝ) / 2) * ∑ n ∈ Icc 1 M, s (n + i * M) := by
  rw [blockGaussianSeq_def, neg_div, Real.rpow_neg (Nat.cast_nonneg M), Real.sqrt_eq_rpow,
    one_div]

end BlockGaussianSeq

/-! ### 4. Trace Character and Gold Codes over $\mathbb{F}_{2^n}$ -/

section GoldCodeDefs

/-- Equivalence between the Frobenius trace sum $\sum_{j=1}^n x^{2^j}$ and Mathlib's
`Algebra.trace (ZMod 2) F` over a finite field `F` of degree `n` over `ZMod 2`. -/
theorem algebraMap_trace_zmod_two_eq_sum_Icc {F : Type*} [Field F] [Finite F]
    [instAlg : Algebra (ZMod 2) F] {n : ℕ} (hfin : Module.finrank (ZMod 2) F = n) (x : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) = ∑ j ∈ Icc 1 n, x ^ (2 ^ j) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have _ : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    have hlt := Fintype.one_lt_card (α := F)
    rw [hcard, hn', pow_zero] at hlt
    omega
  have halg : instAlg = ZMod.algebra F 2 :=
    Algebra.algebra_ext _ _ fun c ↦
      congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _)) c
  subst halg
  rw [FiniteField.algebraMap_trace_zmod_eq_sum_pow 2 x, hfin]
  have hleft : range n = insert 0 (Icc 1 (n - 1)) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  have hright : Icc 1 n = insert n (Icc 1 (n - 1)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hleft, hright, sum_insert (by simp), sum_insert (by simp; omega)]
  have hcard_pow : x ^ (2 ^ n) = x ^ (2 ^ 0) := by
    rw [pow_zero, pow_one, ← hcard]; exact FiniteField.pow_card x
  rw [hcard_pow]

/-- Real-valued trace additive character $\psi(x) = (-1)^{\mathrm{Tr}(x)}$ on a field `F` of
characteristic `2`. -/
@[expose] noncomputable def goldTraceChar (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (x : F) : ℝ :=
  (-1 : ℝ) ^ (Algebra.trace (ZMod 2) F x).val

/-- Defining equation for `goldTraceChar`. -/
theorem goldTraceChar_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    goldTraceChar F x = (-1 : ℝ) ^ (Algebra.trace (ZMod 2) F x).val :=
  rfl

/-- `goldTraceChar F x` takes values in `{1, -1}`. -/
theorem goldTraceChar_eq_one_or_neg_one (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    goldTraceChar F x = 1 ∨ goldTraceChar F x = -1 := by
  rw [goldTraceChar_def]
  have hlt : (Algebra.trace (ZMod 2) F x).val < 2 := ZMod.val_lt _
  interval_cases (Algebra.trace (ZMod 2) F x).val <;> [left; right] <;> norm_num

/-- `(goldTraceChar F x) ^ 2 = 1`. -/
@[simp]
theorem goldTraceChar_sq (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    goldTraceChar F x ^ 2 = 1 := by
  rcases goldTraceChar_eq_one_or_neg_one F x with h | h <;> simp [h]

/-- Additivity-to-multiplicativity:
`goldTraceChar F (x + y) = goldTraceChar F x * goldTraceChar F y`. -/
theorem goldTraceChar_add (F : Type*) [Field F] [Algebra (ZMod 2) F] (x y : F) :
    goldTraceChar F (x + y) = goldTraceChar F x * goldTraceChar F y := by
  simp only [goldTraceChar_def, map_add, ZMod.val_add]
  have hmod : ∀ a b : ℕ, (-1 : ℝ) ^ ((a + b) % 2) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := fun a b ↦ by
    rw [← pow_add, ← Nat.div_add_mod (a + b) 2, pow_add, pow_mul]
    norm_num
  exact hmod _ _

@[simp]
theorem goldTraceChar_zero (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    goldTraceChar F 0 = 1 := by
  simp [goldTraceChar_def]

/-- Complex coercion of `goldTraceChar F x` equals `FiniteField.traceAddChar 2 F x`. -/
theorem goldTraceChar_coe_eq_traceAddChar (F : Type*) [Field F] [instAlg : Algebra (ZMod 2) F]
    [CharP F 2] (x : F) :
    ((goldTraceChar F x : ℝ) : ℂ) = FiniteField.traceAddChar 2 F x := by
  have halg : @Algebra.trace (ZMod 2) F _ _ instAlg x =
      @Algebra.trace (ZMod 2) F _ _ (ZMod.algebra F 2) x := by
    have hEq : instAlg = ZMod.algebra F 2 :=
      Algebra.algebra_ext _ _ fun c ↦
        congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _)) c
    cases hEq; rfl
  rw [goldTraceChar_def, FiniteField.traceAddChar_eq_exp, ← halg]
  push_cast
  have hlt : (Algebra.trace (ZMod 2) F x).val < 2 := ZMod.val_lt _
  interval_cases (Algebra.trace (ZMod 2) F x).val
  · simp
  · simp only [pow_one, Nat.cast_one, mul_one, show (2 : ℂ) * Real.pi * Complex.I / 2 =
      Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

/-- Gold code generated by `α : F` and decimation exponent `r : ℕ`, given by
$s(i) = \psi(\alpha^i + \alpha^{i(2^r + 1)})$. -/
@[expose] noncomputable def goldCode {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (α : F) (r : ℕ) (i : ℕ) : ℝ :=
  goldTraceChar F (α ^ i + α ^ (i * (2 ^ r + 1)))

/-- Defining equation for `goldCode`. -/
theorem goldCode_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (α : F) (r i : ℕ) :
    goldCode α r i = goldTraceChar F (α ^ i + α ^ (i * (2 ^ r + 1))) :=
  rfl

/-- Every value of `goldCode α r i` lies in `{1, -1}`. -/
theorem goldCode_eq_one_or_neg_one {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (α : F) (r i : ℕ) :
    goldCode α r i = 1 ∨ goldCode α r i = -1 :=
  goldTraceChar_eq_one_or_neg_one F _

/-- `(goldCode α r i) ^ 2 = 1`. -/
@[simp]
theorem goldCode_sq {F : Type*} [Field F] [Algebra (ZMod 2) F] (α : F) (r i : ℕ) :
    goldCode α r i ^ 2 = 1 :=
  goldTraceChar_sq F _

/-- Periodicity of `goldCode α r` with period `2 ^ n - 1` when `α` is a primitive
`(2 ^ n - 1)`-th root of unity. -/
theorem goldCode_periodic {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {α : F} (hα : IsPrimitiveRoot α (2 ^ n - 1)) (r i : ℕ) :
    goldCode α r (i + (2 ^ n - 1)) = goldCode α r i := by
  have hpow : α ^ (2 ^ n - 1) = 1 := hα.pow_eq_one
  simp only [goldCode_def, pow_add, hpow, mul_one, add_mul, pow_mul, one_pow]

/-- Complex coercion of `goldCode α r i` via `FiniteField.traceAddChar 2 F`. -/
theorem goldCode_coe_eq_traceAddChar {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [CharP F 2] (α : F) (r i : ℕ) :
    ((goldCode α r i : ℝ) : ℂ) =
      FiniteField.traceAddChar 2 F (α ^ i + (α ^ i) ^ (2 ^ r + 1)) := by
  rw [goldCode_def, goldTraceChar_coe_eq_traceAddChar, pow_mul]

end GoldCodeDefs

/-! ### 5. Maximum-Length LFSRs and the Tausworthe Map -/

section LfsrAndTausworthe

/-- Register transition function $T : \mathbb{F}_2^n \to \mathbb{F}_2^n$ of an `n`-bit LFSR with
characteristic polynomial $f(x) = \sum_{i=0}^n b_i x^i \in \mathbb{F}_2[X]$:
$T(e_0, \dots, e_{n-1}) = (e_1, \dots, e_{n-1}, \sum_{j=0}^{n-1} e_j b_j)$. -/
@[expose] def lfsrStep {n : ℕ} (f : (ZMod 2)[X]) (e : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : i.1 + 1 < n then e ⟨i.1 + 1, h⟩ else ∑ j : Fin n, e j * f.coeff j.1

/-- Defining equation for `lfsrStep`. -/
theorem lfsrStep_def {n : ℕ} (f : (ZMod 2)[X]) (e : Fin n → ZMod 2) :
    lfsrStep f e = fun i ↦
      if h : i.1 + 1 < n then e ⟨i.1 + 1, h⟩ else ∑ j : Fin n, e j * f.coeff j.1 :=
  rfl

/-- Output stream $\mathrm{out}(T^j(\vec{e}_0))$ given by the first register coordinate after
`j` LFSR steps. -/
@[expose] def lfsrOut {n : ℕ} (hn : 0 < n) (f : (ZMod 2)[X]) (e₀ : Fin n → ZMod 2)
    (j : ℕ) : ZMod 2 :=
  ((lfsrStep f)^[j] e₀) ⟨0, hn⟩

/-- Defining equation for `lfsrOut`. -/
theorem lfsrOut_def {n : ℕ} (hn : 0 < n) (f : (ZMod 2)[X]) (e₀ : Fin n → ZMod 2) (j : ℕ) :
    lfsrOut hn f e₀ j = ((lfsrStep f)^[j] e₀) ⟨0, hn⟩ :=
  rfl

/-- Binary-to-real Tausworthe map $\varphi : \mathbb{F}_2^B \to [0, 1)$,
$\varphi(e_0, \dots, e_{B-1}) = \sum_{i=0}^{B-1} e_i \cdot 2^{-(i+1)}$. -/
@[expose] noncomputable def tauswortheMap (B : ℕ) (e : Fin B → ZMod 2) : ℝ :=
  ∑ i : Fin B, ((e i).val : ℝ) * (2 : ℝ) ^ (-((i : ℤ) + 1))

/-- Defining equation for `tauswortheMap`. -/
theorem tauswortheMap_def (B : ℕ) (e : Fin B → ZMod 2) :
    tauswortheMap B e = ∑ i : Fin B, ((e i).val : ℝ) * (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
  rfl

end LfsrAndTausworthe

end Papers.arxiv_2404_02251
