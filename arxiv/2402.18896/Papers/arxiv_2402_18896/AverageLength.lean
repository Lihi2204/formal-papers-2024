module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the maximum size
   of variable-length non-overlapping codes", arXiv:2402.18896 (v1),
   https://arxiv.org/abs/2402.18896v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2402_18896.UpperBound

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The Minimum Average Length of Variable-Length Non-Overlapping Codes

This module formalizes Section 4 of Geyang Wang and Qi Wang, *On the maximum size of
variable-length non-overlapping codes* (`arXiv:2402.18896v1`):

- **Theorem 3** (`\label{thm:L_low}`, Cover–Thomas Theorem 5.31): for any $q$-ary prefix code
  (stated both directly on `InformationTheory.IsPrefixFreeCode` and via Definition 2
  `IsPaperPrefixCode`) for a random variable $X$ with distribution `p : PMF X`, the expected
  codeword length satisfies $L \ge H_q(X)$, with equality if and only if $p_i = q^{-l_i}$ for all
  $i$.
- **Corollary 1**: viewing a nonempty $q$-ary non-overlapping code $S$ of
  cardinality $\tilde{C} = |S|$ as a prefix code for a uniform random variable on $S$, the average
  codeword length $L(S) = \frac{1}{|S|} \sum_{\boldsymbol{s} \in S} |\boldsymbol{s}|$
  (`avgCodeLength`) satisfies the sharp unrounded bound $L(S) \ge \log_q \tilde{C}$ (with equality
  if and only if every codeword has length $\log_q \tilde{C}$, i.e. $q^{|\boldsymbol{s}|} = |S|$)
  and the ceiling inequality $\lceil L(S) \rceil \ge \lceil \log_q \tilde{C} \rceil$.
- **Theorem 4**: for the minimum average codeword length $L$
  (`minAvgCodeLength n q c`) over all $q$-ary variable-length non-overlapping codes
  $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ of cardinality $\tilde{C} = c$ with
  $C(n - 1, q) < c \le C(n, q)$:
  1) $\log_q c \le L \le n$ and $\lceil \log_q c \rceil \le \lceil L \rceil \le n$;
  2) from the classic construction $C(n - 1, q) \ge (q - 1)^{n - 2}$,
     $(n - 2) \log_q (q - 1) < \log_q c \le L \le n$, $(n - 2) \log_q (q - 1) \to n - 2$ as
     $q \to \infty$, and $\lceil (n - 2) \log_q (q - 1) \rceil = n - 2$ for $q \ge n \ge 3$;
  3) from the two-prefix construction $C(n - 1, q) \ge 2 (q - 2)^{n - 2} \ge q^{n - 2}$
     ($q \ge 4(n - 2)$), the literal unweakened Eq. (6) bound $n - 2 < L \le n$ (and hence
     $n - 2 \le L \le n$ and $n - 2 \le \lceil L \rceil \le n$) holds eventually as $q \to \infty$,
     together with joint non-vacuity $C(n - 1, q) < C(n, q)$ for all $q \ge 2^{n + 1}$.

## Main declarations

- `Papers.arxiv_2402_18896.isPrefixFreeCode_iff_isPaperPrefixCode`,
  `Papers.arxiv_2402_18896.expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode`,
  `Papers.arxiv_2402_18896.pmfEntropyBase_le_expectedCodeLength_of_isPaperPrefixCode`,
  `Papers.arxiv_2402_18896.expectedCodeLength_eq_pmfEntropyBase_iff_of_isPaperPrefixCode`:
  bridge between Definition 2 (`IsPaperPrefixCode`) and `InformationTheory.IsPrefixFreeCode`, and
  Theorem 3.
- `Papers.arxiv_2402_18896.avgCodeLength`,
  `Papers.arxiv_2402_18896.expectedCodeLength_uniform_eq_avgCodeLength`,
  `Papers.arxiv_2402_18896.pmfEntropyBase_uniform_eq_logb_card`,
  `Papers.arxiv_2402_18896.logb_card_le_avgCodeLength`,
  `Papers.arxiv_2402_18896.avgCodeLength_eq_logb_card_iff`,
  `Papers.arxiv_2402_18896.ceil_logb_card_le_ceil_avgCodeLength`: Corollary 1.
- `Papers.arxiv_2402_18896.varLenNonOverlappingCodesOfCard`,
  `Papers.arxiv_2402_18896.minAvgCodeLength`,
  `Papers.arxiv_2402_18896.logb_card_le_minAvgCodeLength`,
  `Papers.arxiv_2402_18896.minAvgCodeLength_le_n`,
  `Papers.arxiv_2402_18896.sub_two_mul_logb_lt_minAvgCodeLength`,
  `Papers.arxiv_2402_18896.ceil_sub_two_mul_logb_eq`,
  `Papers.arxiv_2402_18896.tendsto_sub_two_mul_logb`,
  `Papers.arxiv_2402_18896.maxFixedCodeSize_le_pow`,
  `Papers.arxiv_2402_18896.maxFixedCodeSize_pred_lt_maxFixedCodeSize`,
  `Papers.arxiv_2402_18896.sub_two_lt_minAvgCodeLength`,
  `Papers.arxiv_2402_18896.eventually_minAvgCodeLength_bounds`: Theorem 4.

## Source correspondence

Corresponds to `maxsize_arxiv.tex`:
- `\label{thm:L_low}` (Theorem 3, lines 335–341) —
  `expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode`,
  `pmfEntropyBase_le_expectedCodeLength_of_isPaperPrefixCode`,
  `expectedCodeLength_eq_pmfEntropyBase_iff_of_isPaperPrefixCode`.
- `\label{cor:L_low}` (Corollary 1, lines 346–356) — `avgCodeLength`,
  `expectedCodeLength_uniform_eq_avgCodeLength`, `pmfEntropyBase_uniform_eq_logb_card`,
  `logb_card_le_avgCodeLength`, `avgCodeLength_eq_logb_card_iff`,
  `ceil_logb_card_le_ceil_avgCodeLength`,
  `avgCodeLength_eq_ceil_logb_card_of_forall_length_eq`.
- `\label{thm:L}` (Theorem 4, lines 358–391) — `varLenNonOverlappingCodesOfCard`,
  `minAvgCodeLength`, `exists_isFixedLenNonOverlapping_of_le_maxFixedCodeSize`,
  `logb_card_le_minAvgCodeLength`, `minAvgCodeLength_le_n`,
  `ceil_logb_card_le_ceil_minAvgCodeLength`, `sub_two_mul_logb_lt_minAvgCodeLength`,
  `ceil_sub_two_mul_logb_eq`, `tendsto_sub_two_mul_logb`,
  `maxFixedCodeSize_pred_lt_maxFixedCodeSize`, `sub_two_lt_minAvgCodeLength`,
  `eventually_minAvgCodeLength_bounds`.

## Formalization Notes

In `arXiv:2402.18896v1`, Corollary 1 (`\label{cor:L_low}`, lines 346–356) and Eq. (5) of
Theorem 4 (`\label{thm:L}`, line 361) apply an integer ceiling $\lceil \log_q \tilde{C} \rceil$ on
the right-hand side while leaving the rational average length
$L(S) = \frac{1}{|S|} \sum_{\boldsymbol{s} \in S} |\boldsymbol{s}|$ un-ceiled on the left-hand
side, and Corollary 1 states that $L = \lceil \log_q \tilde{C} \rceil$ holds if and only if every
codeword has length $\lceil \log_q \tilde{C} \rceil$. Applying Theorem 3 to the uniform
distribution on $S$ yields the sharp unrounded bound $L(S) \ge \log_q \tilde{C}$ (with equality
iff $|\boldsymbol{s}| = \log_q \tilde{C}$ for all $\boldsymbol{s} \in S$) and the ceiling bound
$\lceil L(S) \rceil \ge \lceil \log_q \tilde{C} \rceil$, while Eq. (6) ($n - 2 \le L \le n$ as
$q \to \infty$) holds literally without ceiling or $\varepsilon$-slack; see
`README.md#formalization-notes` and
`Papers.arxiv_2402_18896.Counterexamples`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_18896

open Filter InformationTheory List PaperLib

section TheoremThree

variable {X α : Type*} [Fintype X]

/-- **Theorem 3 (`\label{thm:L_low}`, equality condition on `InformationTheory.IsPrefixFreeCode`)**:
For any $q \ge 2$, any discrete distribution `p : PMF X`, and any injective $q$-ary prefix-free
source code `c : X → List (Fin q)` (`IsPrefixFreeCode c`), equality $L = H_q(X)$ holds if and only
if $p(x) = q^{-|c(x)|}$ for every $x \in X$. -/
theorem expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode {q : ℕ} (hq : 2 ≤ q)
    (p : PMF X) {c : X → List (Fin q)} (hc : IsPrefixFreeCode c) :
    expectedCodeLength p (fun x ↦ (c x).length) = pmfEntropyBase q p ↔
      ∀ x : X, (p x).toReal = (1 / (q : ℝ)) ^ (c x).length := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hKraft : ∑ x : X, (1 / (q : ℝ)) ^ (c x).length ≤ 1 := by
    simpa [Fintype.card_fin] using hc.sum_one_div_card_pow_length_le_one
  exact expectedCodeLength_eq_pmfEntropyBase_iff hq p hKraft

/-- An assignment `c : X → List α` without empty codewords is an injective prefix-free source code
(`InformationTheory.IsPrefixFreeCode c`) if and only if `c` is injective and its codeword set
`Finset.univ.image c` satisfies Definition 2 (`IsPaperPrefixCode`). -/
theorem isPrefixFreeCode_iff_isPaperPrefixCode [DecidableEq α] {c : X → List α}
    (hne : ∀ x : X, c x ≠ []) :
    IsPrefixFreeCode c ↔ Function.Injective c ∧ IsPaperPrefixCode (Finset.univ.image c) := by
  have hε : [] ∉ (Finset.univ.image c : Finset (List α)) := by
    rw [Finset.mem_image]
    rintro ⟨x, _, hx⟩
    exact hne x hx
  rw [isPrefixFreeCode_iff, isPaperPrefixCode_iff_isPrefixFree hε]
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- **Theorem 3 (`\label{thm:L_low}`, inequality)**: For any $q \ge 2$, any discrete random variable
distribution `p : PMF X`, and any injective $q$-ary prefix code `c : X → List (Fin q)`
(`IsPaperPrefixCode (Finset.univ.image c)`) without empty codewords, the expected codeword length
$L = \sum_{x \in X} p(x) |c(x)|$ satisfies $L \ge H_q(X)$. -/
theorem pmfEntropyBase_le_expectedCodeLength_of_isPaperPrefixCode {q : ℕ} (hq : 2 ≤ q)
    (p : PMF X) {c : X → List (Fin q)} (hinj : Function.Injective c)
    (hpref : IsPaperPrefixCode (Finset.univ.image c)) (hne : ∀ x : X, c x ≠ []) :
    pmfEntropyBase q p ≤ expectedCodeLength p (fun x ↦ (c x).length) := by
  have hc : IsPrefixFreeCode c :=
    (isPrefixFreeCode_iff_isPaperPrefixCode hne).mpr ⟨hinj, hpref⟩
  simpa [Fintype.card_fin] using
    hc.pmfEntropyBase_le_expectedCodeLength (by simpa [Fintype.card_fin] using hq) p

/-- **Theorem 3 (`\label{thm:L_low}`, equality condition)**: For any $q \ge 2$, any distribution
`p : PMF X`, and any injective $q$-ary prefix code `c : X → List (Fin q)` without empty codewords,
equality $L = H_q(X)$ holds if and only if $p(x) = q^{-|c(x)|}$ for every $x \in X$. -/
theorem expectedCodeLength_eq_pmfEntropyBase_iff_of_isPaperPrefixCode {q : ℕ} (hq : 2 ≤ q)
    (p : PMF X) {c : X → List (Fin q)} (hinj : Function.Injective c)
    (hpref : IsPaperPrefixCode (Finset.univ.image c)) (hne : ∀ x : X, c x ≠ []) :
    expectedCodeLength p (fun x ↦ (c x).length) = pmfEntropyBase q p ↔
      ∀ x : X, (p x).toReal = (1 / (q : ℝ)) ^ (c x).length :=
  expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode hq p
    ((isPrefixFreeCode_iff_isPaperPrefixCode hne).mpr ⟨hinj, hpref⟩)

end TheoremThree

section CorollaryOne

variable {α : Type*}

/-- The average codeword length $L(S) = \frac{1}{|S|} \sum_{\boldsymbol{s} \in S} |\boldsymbol{s}|$
of a finite code `S : Finset (List α)` (Section 4, Corollary 1, line 347). -/
def avgCodeLength (S : Finset (List α)) : ℝ :=
  (∑ s ∈ S, (s.length : ℝ)) / (S.card : ℝ)

lemma avgCodeLength_def (S : Finset (List α)) :
    avgCodeLength S = (∑ s ∈ S, (s.length : ℝ)) / (S.card : ℝ) := rfl

@[simp, grind =]
lemma avgCodeLength_empty : avgCodeLength (∅ : Finset (List α)) = 0 := by
  simp [avgCodeLength]

lemma avgCodeLength_nonneg (S : Finset (List α)) : 0 ≤ avgCodeLength S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every nonempty fixed-length code $S \subseteq A^n$ of length $n$ has average codeword length
$L(S) = n$. -/
theorem avgCodeLength_of_isFixedLenCode {n : ℕ} {S : Finset (List α)}
    (hfix : IsFixedLenCode n S) (hne : S.Nonempty) :
    avgCodeLength S = n := by
  rw [avgCodeLength_def]
  have hsum : ∑ s ∈ S, (s.length : ℝ) = (S.card : ℝ) * (n : ℝ) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hfix s hs], Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_ne_zero)]

/-- Every variable-length code $S \subseteq \bigcup_{i=2}^n A^i$ has average codeword length
$L(S) \le n$. -/
theorem avgCodeLength_le_of_isVarLenCode {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenCode n S) :
    avgCodeLength S ≤ n := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [avgCodeLength_def, div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    calc
      ∑ s ∈ S, (s.length : ℝ) ≤ ∑ _s ∈ S, (n : ℝ) :=
        Finset.sum_le_sum fun s hs ↦ by exact_mod_cast (hS s hs).2
      _ = (n : ℝ) * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Every nonempty variable-length code $S \subseteq \bigcup_{i=2}^n A^i$ has average codeword
length $L(S) \ge 2$. -/
theorem two_le_avgCodeLength_of_isVarLenCode {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenCode n S) (hne : S.Nonempty) :
    2 ≤ avgCodeLength S := by
  rw [avgCodeLength_def, le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
  calc
    (2 : ℝ) * (S.card : ℝ) = ∑ _s ∈ S, (2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ S, (s.length : ℝ) :=
      Finset.sum_le_sum fun s hs ↦ by exact_mod_cast (hS s hs).1

/-- For a nonempty code `S : Finset (List α)`, the expected codeword length under the uniform
distribution on `↥S` (`PMF.uniformOfFinset Finset.univ`) equals `avgCodeLength S`. -/
theorem expectedCodeLength_uniform_eq_avgCodeLength {S : Finset (List α)} (hne : S.Nonempty) :
    expectedCodeLength
      (PMF.uniformOfFinset (Finset.univ : Finset ↥S)
        (by have := hne.to_subtype; exact Finset.univ_nonempty))
      (fun s : ↥S ↦ s.1.length) = avgCodeLength S := by
  have : Nonempty ↥S := hne.to_subtype
  rw [expectedCodeLength_def, avgCodeLength_def]
  have hterm : ∀ s : ↥S,
      (PMF.uniformOfFinset (Finset.univ : Finset ↥S) Finset.univ_nonempty s).toReal *
        (s.1.length : ℝ) = (S.card : ℝ)⁻¹ * (s.1.length : ℝ) := by
    intro s
    rw [PMF.uniformOfFinset_def, PMF.ofFinset_apply]
    simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_coe_sort S (fun s ↦ (s.length : ℝ)),
    div_eq_inv_mul]

/-- For a nonempty code `S : Finset (List α)` and base $q \in \mathbb{N}$, the base-$q$ Shannon
entropy of the uniform distribution on `↥S` equals $\log_q |S|$. -/
theorem pmfEntropyBase_uniform_eq_logb_card {q : ℕ} {S : Finset (List α)} (hne : S.Nonempty) :
    pmfEntropyBase q
      (PMF.uniformOfFinset (Finset.univ : Finset ↥S)
        (by have := hne.to_subtype; exact Finset.univ_nonempty)) =
      Real.logb q S.card := by
  have : Nonempty ↥S := hne.to_subtype
  rw [pmfEntropyBase_def]
  have hterm : ∀ s : ↥S,
      Real.negMulLog
        ((PMF.uniformOfFinset (Finset.univ : Finset ↥S) Finset.univ_nonempty s).toReal) =
      (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) := by
    intro s
    rw [PMF.uniformOfFinset_def, PMF.ofFinset_apply]
    simp [Real.negMulLog, Real.log_inv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, Real.logb]

/-- The subtype inclusion `Subtype.val : ↥S → List α` of any non-overlapping code $S$ without the
empty word `[]` is an injective prefix-free source code (`IsPrefixFreeCode`). -/
theorem isPrefixFreeCode_subtypeVal_of_isStrongNonOverlappingSet {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α))) (hε : [] ∉ S) :
    IsPrefixFreeCode (Subtype.val : ↥S → List α) := by
  refine ⟨Subtype.val_injective, ?_⟩
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  exact isPrefixFree_of_isStrongNonOverlappingSet hS hε

/-- **Corollary 1 (`\label{cor:L_low}`, sharp unrounded lower bound)**:
For any $q \ge 2$ and any nonempty $q$-ary non-overlapping code `S : Finset (List (Fin q))` with
`[] ∉ S`, the average codeword length $L(S)$ satisfies $L(S) \ge \log_q |S|$. -/
theorem logb_card_le_avgCodeLength {q : ℕ} (hq : 2 ≤ q) {S : Finset (List (Fin q))}
    (hS : IsStrongNonOverlappingSet (S : Set (List (Fin q)))) (hε : [] ∉ S) (hne : S.Nonempty) :
    Real.logb q S.card ≤ avgCodeLength S := by
  have : Nonempty ↥S := hne.to_subtype
  let u : PMF ↥S := PMF.uniformOfFinset (Finset.univ : Finset ↥S) Finset.univ_nonempty
  have hc : IsPrefixFreeCode (Subtype.val : ↥S → List (Fin q)) :=
    isPrefixFreeCode_subtypeVal_of_isStrongNonOverlappingSet hS hε
  rw [← pmfEntropyBase_uniform_eq_logb_card hne,
    ← expectedCodeLength_uniform_eq_avgCodeLength hne]
  simpa only [Fintype.card_fin] using
    hc.pmfEntropyBase_le_expectedCodeLength (by simpa [Fintype.card_fin] using hq) u

/-- **Corollary 1 (`\label{cor:L_low}`, sharp unrounded equality characterization)**:
For any $q \ge 2$ and any nonempty $q$-ary non-overlapping code `S : Finset (List (Fin q))` with
`[] ∉ S`, equality $L(S) = \log_q |S|$ holds if and only if every codeword $\boldsymbol{s} \in S$
has length $|\boldsymbol{s}| = \log_q |S|$ (equivalently $q^{|\boldsymbol{s}|} = |S|$). -/
theorem avgCodeLength_eq_logb_card_iff {q : ℕ} (hq : 2 ≤ q) {S : Finset (List (Fin q))}
    (hS : IsStrongNonOverlappingSet (S : Set (List (Fin q)))) (hε : [] ∉ S) (hne : S.Nonempty) :
    avgCodeLength S = Real.logb q S.card ↔
      ∀ s ∈ S, (s.length : ℝ) = Real.logb q S.card := by
  have : Nonempty ↥S := hne.to_subtype
  let u : PMF ↥S := PMF.uniformOfFinset (Finset.univ : Finset ↥S) Finset.univ_nonempty
  have hc : IsPrefixFreeCode (Subtype.val : ↥S → List (Fin q)) :=
    isPrefixFreeCode_subtypeVal_of_isStrongNonOverlappingSet hS hε
  have heq_iff := expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode hq u hc
  rw [expectedCodeLength_uniform_eq_avgCodeLength hne,
    pmfEntropyBase_uniform_eq_logb_card hne] at heq_iff
  rw [heq_iff]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  constructor
  · intro hall s hs
    have hs_eq := hall ⟨s, hs⟩
    simp only [u, PMF.uniformOfFinset_def, PMF.ofFinset_apply, Finset.mem_coe,
      Finset.mem_univ, Set.indicator_of_mem, Finset.card_univ, Fintype.card_coe,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, inv_pow] at hs_eq
    have hpow : (q : ℝ) ^ s.length = (S.card : ℝ) := inv_injective hs_eq.symm
    rw [← hpow, Real.logb_pow, Real.logb_self_eq_one hq_gt1, mul_one]
  · intro hall ⟨s, hs⟩
    simp only [u, PMF.uniformOfFinset_def, PMF.ofFinset_apply, Finset.mem_coe,
      Finset.mem_univ, Set.indicator_of_mem, Finset.card_univ, Fintype.card_coe,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, inv_pow]
    have hlen : (s.length : ℝ) = Real.logb q S.card := hall s hs
    have hpow : (q : ℝ) ^ s.length = (S.card : ℝ) := by
      rw [← Real.rpow_natCast, hlen, Real.rpow_logb hq_pos hq_gt1.ne' hcard_pos]
    rw [hpow]

/-- **Corollary 1 (`\label{cor:L_low}`, ceiling lower bound)**:
For any $q \ge 2$ and any nonempty $q$-ary non-overlapping code `S : Finset (List (Fin q))` with
`[] ∉ S`, $\lceil \log_q |S| \rceil \le \lceil L(S) \rceil$. -/
theorem ceil_logb_card_le_ceil_avgCodeLength {q : ℕ} (hq : 2 ≤ q) {S : Finset (List (Fin q))}
    (hS : IsStrongNonOverlappingSet (S : Set (List (Fin q)))) (hε : [] ∉ S) (hne : S.Nonempty) :
    ⌈Real.logb q S.card⌉₊ ≤ ⌈avgCodeLength S⌉₊ :=
  Nat.ceil_mono (logb_card_le_avgCodeLength hq hS hε hne)

/-- Sufficiency direction of Corollary 1: if every codeword in a nonempty
code $S$ has length $\lceil \log_q |S| \rceil$, then $L(S) = \lceil \log_q |S| \rceil$. -/
theorem avgCodeLength_eq_ceil_logb_card_of_forall_length_eq {q : ℕ} {S : Finset (List (Fin q))}
    (hne : S.Nonempty) (hall : ∀ s ∈ S, s.length = ⌈Real.logb q S.card⌉₊) :
    avgCodeLength S = ⌈Real.logb q S.card⌉₊ :=
  avgCodeLength_of_isFixedLenCode hall hne

end CorollaryOne

section TheoremFour

/-- The finite family of all $q$-ary variable-length non-overlapping codes
$S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ with cardinality $|S| = c$ (Section 4, line 328 and
Theorem 4). -/
def varLenNonOverlappingCodesOfCard (n q c : ℕ) : Finset (Finset (List (Fin q))) :=
  (varLenWords (Fin q) n).powerset.filter fun S ↦
    IsStrongNonOverlappingSet (S : Set (List (Fin q))) ∧ S.card = c

@[simp, grind =]
lemma mem_varLenNonOverlappingCodesOfCard_iff {n q c : ℕ} {S : Finset (List (Fin q))} :
    S ∈ varLenNonOverlappingCodesOfCard n q c ↔
      IsVarLenNonOverlapping n S ∧ S.card = c := by
  simp only [varLenNonOverlappingCodesOfCard, Finset.mem_filter, Finset.mem_powerset,
    isVarLenNonOverlapping_iff, isVarLenCode_iff_subset_varLenWords, and_assoc]

/-- By dropping $C(n, q) - c$ codewords from a maximum fixed-length non-overlapping code of length
$n$, there exists a fixed-length $q$-ary non-overlapping code of length $n$ and cardinality $c$
for every $c \le C(n, q)$ (Section 4, proof of Theorem 4, line 371). -/
theorem exists_isFixedLenNonOverlapping_of_le_maxFixedCodeSize {n q c : ℕ}
    (hc : c ≤ maxFixedCodeSize n q) :
    ∃ S : Finset (List (Fin q)), IsFixedLenNonOverlapping n S ∧ S.card = c := by
  obtain ⟨S_max, hS_max, hcard_max⟩ := exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize n q
  rw [← hcard_max] at hc
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨S, ⟨fun s hs ↦ hS_max.1 s (hsub hs), hS_max.2.mono (Finset.coe_subset.mpr hsub)⟩, hcard⟩

/-- Whenever $2 \le n$ and $c \le C(n, q)$, the family `varLenNonOverlappingCodesOfCard n q c` is
nonempty. -/
theorem varLenNonOverlappingCodesOfCard_nonempty {n q c : ℕ} (hn : 2 ≤ n)
    (hc : c ≤ maxFixedCodeSize n q) :
    (varLenNonOverlappingCodesOfCard n q c).Nonempty := by
  obtain ⟨S, hS, hcard⟩ := exists_isFixedLenNonOverlapping_of_le_maxFixedCodeSize hc
  exact ⟨S, mem_varLenNonOverlappingCodesOfCard_iff.mpr
    ⟨hS.isVarLenNonOverlapping hn, hcard⟩⟩

/-- The minimum average codeword length $L$ over all $q$-ary variable-length non-overlapping codes
$S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ with cardinality $|S| = c$ (Section 4, line 328 and
Theorem 4, line 359). -/
def minAvgCodeLength (n q c : ℕ) : ℝ :=
  if h : (varLenNonOverlappingCodesOfCard n q c).Nonempty then
    (varLenNonOverlappingCodesOfCard n q c).inf' h avgCodeLength
  else 0

/-- Every variable-length $q$-ary non-overlapping code $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$
with $|S| = c$ has average codeword length at least `minAvgCodeLength n q c`. -/
theorem minAvgCodeLength_le_avgCodeLength {n q c : ℕ} {S : Finset (List (Fin q))}
    (hS : IsVarLenNonOverlapping n S) (hcard : S.card = c) :
    minAvgCodeLength n q c ≤ avgCodeLength S := by
  have hmem : S ∈ varLenNonOverlappingCodesOfCard n q c :=
    mem_varLenNonOverlappingCodesOfCard_iff.mpr ⟨hS, hcard⟩
  have hne : (varLenNonOverlappingCodesOfCard n q c).Nonempty := ⟨S, hmem⟩
  simp only [minAvgCodeLength, hne, ↓reduceDIte]
  exact Finset.inf'_le avgCodeLength hmem

/-- For $2 \le n$ and $c \le C(n, q)$, there exists an optimal variable-length $q$-ary
non-overlapping code $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ with $|S| = c$ attaining
`avgCodeLength S = minAvgCodeLength n q c`. -/
theorem exists_avgCodeLength_eq_minAvgCodeLength {n q c : ℕ} (hn : 2 ≤ n)
    (hc : c ≤ maxFixedCodeSize n q) :
    ∃ S : Finset (List (Fin q)),
      IsVarLenNonOverlapping n S ∧ S.card = c ∧ avgCodeLength S = minAvgCodeLength n q c := by
  have hne := varLenNonOverlappingCodesOfCard_nonempty hn hc
  obtain ⟨S, hmem, hinf⟩ :=
    Finset.exists_mem_eq_inf' hne avgCodeLength
  rcases mem_varLenNonOverlappingCodesOfCard_iff.mp hmem with ⟨hS, hcard⟩
  refine ⟨S, hS, hcard, ?_⟩
  simp only [minAvgCodeLength, hne, ↓reduceDIte, hinf]

/-- **Theorem 4 (`\label{thm:L}`, upper bound $L \le n$, line 361 & lines 370–371)**:
For $2 \le n$ and $1 \le c \le C(n, q)$, the minimum average codeword length satisfies
`minAvgCodeLength n q c ≤ n`. -/
theorem minAvgCodeLength_le_n {n q c : ℕ} (hn : 2 ≤ n) (hc_pos : 1 ≤ c)
    (hc : c ≤ maxFixedCodeSize n q) :
    minAvgCodeLength n q c ≤ n := by
  obtain ⟨S, hS, hcard⟩ := exists_isFixedLenNonOverlapping_of_le_maxFixedCodeSize hc
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  calc
    minAvgCodeLength n q c ≤ avgCodeLength S :=
      minAvgCodeLength_le_avgCodeLength (hS.isVarLenNonOverlapping hn) hcard
    _ = n := avgCodeLength_of_isFixedLenCode hS.1 hne

/-- **Theorem 4 (`\label{thm:L}`, sharp lower bound $\log_q \tilde{C} \le L$)**:
For $2 \le n$, $2 \le q$, and $1 \le c \le C(n, q)$,
$\log_q c \le \mathrm{minAvgCodeLength}(n, q, c)$. -/
theorem logb_card_le_minAvgCodeLength {n q c : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hc_pos : 1 ≤ c) (hc : c ≤ maxFixedCodeSize n q) :
    Real.logb q c ≤ minAvgCodeLength n q c := by
  obtain ⟨S, hS, hcard, hmin⟩ := exists_avgCodeLength_eq_minAvgCodeLength hn hc
  rw [← hmin, ← hcard]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hε : [] ∉ S := fun hnil ↦ by
    have h2 := (hS.1 [] hnil).1
    simp at h2
  exact logb_card_le_avgCodeLength hq hS.2 hε hne

/-- **Theorem 4 (`\label{thm:L}`, Eq. (5) ceiling bounds)**:
For $2 \le n$, $2 \le q$, and $1 \le c \le C(n, q)$,
$\lceil \log_q c \rceil \le \lceil \mathrm{minAvgCodeLength}(n, q, c) \rceil \le n$. -/
theorem ceil_logb_card_le_ceil_minAvgCodeLength {n q c : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hc_pos : 1 ≤ c) (hc : c ≤ maxFixedCodeSize n q) :
    ⌈Real.logb q c⌉₊ ≤ ⌈minAvgCodeLength n q c⌉₊ ∧ ⌈minAvgCodeLength n q c⌉₊ ≤ n :=
  ⟨Nat.ceil_mono (logb_card_le_minAvgCodeLength hn hq hc_pos hc),
    Nat.ceil_le.mpr (minAvgCodeLength_le_n hn hc_pos hc)⟩

/-- **Theorem 4 (`\label{thm:L}`, lines 374–387)**:
When $2 \le n$, $2 \le q$, and $C(n - 1, q) < c \le C(n, q)$, the classic lower bound
$C(n - 1, q) \ge (q - 1)^{n - 2}$ implies
$(n - 2) \log_q (q - 1) < \mathrm{minAvgCodeLength}(n, q, c)$. -/
theorem sub_two_mul_logb_lt_minAvgCodeLength {n q c : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hlo : maxFixedCodeSize (n - 1) q < c) (hhi : c ≤ maxFixedCodeSize n q) :
    ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1) < minAvgCodeLength n q c := by
  have hpow_le : (q - 1) ^ (n - 2) ≤ maxFixedCodeSize (n - 1) q := by
    simpa [Nat.sub_sub] using pow_sub_one_le_maxFixedCodeSize (m := n - 1) (by omega) (by omega)
  have hpow_lt : (q - 1) ^ (n - 2) < c := hpow_le.trans_lt hlo
  have hpow_pos : 0 < (q - 1) ^ (n - 2) := Nat.pow_pos (by omega)
  have hc_pos : 1 ≤ c := by omega
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog_lt : ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1) < Real.logb q c := by
    have h1 : ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1) =
        Real.logb q (((q - 1) ^ (n - 2) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Real.logb_pow]
    rw [h1]
    exact Real.logb_lt_logb hq_gt1 (by exact_mod_cast hpow_pos) (by exact_mod_cast hpow_lt)
  exact hlog_lt.trans_le (logb_card_le_minAvgCodeLength hn hq hc_pos hhi)

/-- Elementary telescoping power inequality: for all $m, q \in \mathbb{N}$,
$(q - m - 1) q^m \le (q - 1)^{m + 1}$. -/
theorem sub_mul_pow_le_sub_one_pow (m q : ℕ) :
    (q - m - 1) * q ^ m ≤ (q - 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt (m + 2) q with hq | hq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      have hstep : (m + 2 + d - (m + 1) - 1) * (m + 2 + d) ≤
          (m + 2 + d - 1) * (m + 2 + d - m - 1) := by
        have h1 : m + 2 + d - (m + 1) - 1 = d := by omega
        have h2 : m + 2 + d - 1 = m + 1 + d := by omega
        have h3 : m + 2 + d - m - 1 = 1 + d := by omega
        rw [h1, h2, h3]
        nlinarith
      calc
        (m + 2 + d - (m + 1) - 1) * (m + 2 + d) ^ (m + 1)
          = ((m + 2 + d - (m + 1) - 1) * (m + 2 + d)) * (m + 2 + d) ^ m := by
            rw [pow_succ', ← mul_assoc]
        _ ≤ ((m + 2 + d - 1) * (m + 2 + d - m - 1)) * (m + 2 + d) ^ m :=
            Nat.mul_le_mul_right _ hstep
        _ = (m + 2 + d - 1) * ((m + 2 + d - m - 1) * (m + 2 + d) ^ m) := by ring
        _ ≤ (m + 2 + d - 1) * (m + 2 + d - 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
        _ = (m + 2 + d - 1) ^ (m + 1 + 1) := (pow_succ' _ _).symm
    · have hzero : q - (m + 1) - 1 = 0 := by omega
      simp [hzero]

/-- **Theorem 4 (`\label{thm:L}`, line 388)**: For $n \ge 3$ and every alphabet size $q \ge n$,
$\lceil (n - 2) \log_q (q - 1) \rceil = n - 2$. -/
theorem ceil_sub_two_mul_logb_eq {n q : ℕ} (hn : 3 ≤ n) (hq : n ≤ q) :
    ⌈((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1)⌉₊ = n - 2 := by
  set m := n - 3
  have hm1 : n - 2 = m + 1 := by omega
  have hq_ge : m + 3 ≤ q := by omega
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hpow_lt : q ^ m < (q - 1) ^ (m + 1) := by
    have hq_pos : 0 < q ^ m := Nat.pow_pos (by omega)
    have h2 : 2 ≤ q - m - 1 := by omega
    calc
      q ^ m < 2 * q ^ m := by omega
      _ ≤ (q - m - 1) * q ^ m := Nat.mul_le_mul_right _ h2
      _ ≤ (q - 1) ^ (m + 1) := sub_mul_pow_le_sub_one_pow m q
  have hgt : (m : ℝ) < ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1) := by
    rw [hm1]
    have hlhs : (m : ℝ) = Real.logb q ((q ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq_gt1, mul_one]
    have hrhs : ((m + 1 : ℕ) : ℝ) * Real.logb q (q - 1) =
        Real.logb q (((q - 1) ^ (m + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Real.logb_pow]
    rw [hlhs, hrhs]
    exact Real.logb_lt_logb hq_gt1 (by exact_mod_cast Nat.pow_pos (by omega : 0 < q))
      (by exact_mod_cast hpow_lt)
  have hle : ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1) ≤ ((n - 2 : ℕ) : ℝ) := by
    have hlogb_le1 : Real.logb q (q - 1) ≤ 1 := by
      rw [Real.logb, div_le_one hlogq_pos]
      exact Real.log_le_log (by linarith) (by linarith)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlogb_le1
  have hceil_le : ⌈((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1)⌉₊ ≤ n - 2 :=
    Nat.ceil_le.mpr hle
  have hlt_ceil : m < ⌈((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1)⌉₊ :=
    Nat.lt_ceil.mpr hgt
  omega

/-- Quantitative sandwich $\frac{k}{k + 1} \le \log_q (q - 1) \le 1$ for all $k \ge 1$ and
$q \ge k + 2$. -/
theorem div_le_logb_sub_one {k q : ℕ} (hk : 1 ≤ k) (hq : k + 2 ≤ q) :
    (k : ℝ) / (k + 1 : ℝ) ≤ Real.logb q (q - 1) ∧ Real.logb q (q - 1) ≤ 1 := by
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hpow_le : q ^ k ≤ (q - 1) ^ (k + 1) := by
    have h1 : 1 ≤ q - k - 1 := by omega
    calc
      q ^ k = 1 * q ^ k := (one_mul _).symm
      _ ≤ (q - k - 1) * q ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ (q - 1) ^ (k + 1) := sub_mul_pow_le_sub_one_pow k q
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hlhs : (k : ℝ) = Real.logb q ((q ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq_gt1, mul_one]
    have hrhs : Real.logb q (q - 1) * ((k : ℝ) + 1) =
        Real.logb q (((q - 1) ^ (k + 1) : ℕ) : ℝ) := by
      rw [mul_comm, ← Nat.cast_add_one, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q),
        Nat.cast_one, Real.logb_pow]
    calc
      (k : ℝ) = Real.logb q ((q ^ k : ℕ) : ℝ) := hlhs
      _ ≤ Real.logb q (((q - 1) ^ (k + 1) : ℕ) : ℝ) :=
        (Real.logb_le_logb hq_gt1 (by exact_mod_cast Nat.pow_pos (by omega : 0 < q))
          (by exact_mod_cast Nat.pow_pos (by omega : 0 < q - 1))).mpr
          (by exact_mod_cast hpow_le)
      _ = Real.logb q (q - 1) * ((k : ℝ) + 1) := hrhs.symm
  · rw [Real.logb, div_le_one hlogq_pos]
    exact Real.log_le_log (by linarith) (by linarith)

/-- As $q \to \infty$, $\log_q (q - 1) \to 1$. -/
theorem tendsto_logb_sub_one :
    Tendsto (fun q : ℕ ↦ Real.logb q (q - 1)) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 3, fun q hq ↦ ?_⟩
  have hbounds := div_le_logb_sub_one (k := k + 1) (q := q) (by omega) (by omega)
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hbounds.2]), neg_sub]
  have hsub : 1 - ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) =
      1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    field_simp
    ring
  have hle : 1 - Real.logb q (q - 1) ≤ 1 / ((k : ℝ) + 1) := by
    calc
      1 - Real.logb q (q - 1)
        ≤ 1 - ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by linarith [hbounds.1]
      _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) := hsub
      _ ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  exact hle.trans_lt hk

/-- **Theorem 4 (`\label{thm:L}`, lines 387–388)**:
As $q \to \infty$, $(n - 2) \log_q (q - 1) \to n - 2$. -/
theorem tendsto_sub_two_mul_logb (n : ℕ) :
    Tendsto (fun q : ℕ ↦ ((n - 2 : ℕ) : ℝ) * Real.logb q (q - 1))
      atTop (nhds ((n - 2 : ℕ) : ℝ)) := by
  simpa only [mul_one] using tendsto_logb_sub_one.const_mul ((n - 2 : ℕ) : ℝ)

/-- Trivial ambient cardinality bound $C(m, q) \le q^m$. -/
theorem maxFixedCodeSize_le_pow (m q : ℕ) : maxFixedCodeSize m q ≤ q ^ m := by
  rw [maxFixedCodeSize_def]
  refine Finset.sup_le fun S hS ↦ ?_
  have hsub : S ⊆ wordsOfLength (Fin q) m :=
    isFixedLenCode_iff_subset_wordsOfLength.mp (mem_fixedLenNonOverlappingCodes_iff.mp hS).1
  calc
    S.card ≤ (wordsOfLength (Fin q) m).card := Finset.card_le_card hsub
    _ = q ^ m := by simp [card_wordsOfLength]

/-- Elementary discrete Bernoulli inequality: $(q - 2 m) q^m \le q (q - 2)^m$. -/
private lemma sub_two_mul_pow_le_mul_sub_two_pow (m q : ℕ) :
    (q - 2 * m) * q ^ m ≤ q * (q - 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt (2 * (m + 1)) q with hq | hq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      have hstep : (2 * (m + 1) + d - 2 * (m + 1)) * (2 * (m + 1) + d) ≤
          (2 * (m + 1) + d - 2) * (2 * (m + 1) + d - 2 * m) := by
        have h1 : 2 * (m + 1) + d - 2 * (m + 1) = d := by omega
        have h2 : 2 * (m + 1) + d - 2 = 2 * m + d := by omega
        have h3 : 2 * (m + 1) + d - 2 * m = 2 + d := by omega
        rw [h1, h2, h3]
        nlinarith
      calc
        (2 * (m + 1) + d - 2 * (m + 1)) * (2 * (m + 1) + d) ^ (m + 1)
          = ((2 * (m + 1) + d - 2 * (m + 1)) * (2 * (m + 1) + d)) *
              (2 * (m + 1) + d) ^ m := by
            rw [pow_succ', ← mul_assoc]
        _ ≤ ((2 * (m + 1) + d - 2) * (2 * (m + 1) + d - 2 * m)) *
              (2 * (m + 1) + d) ^ m := Nat.mul_le_mul_right _ hstep
        _ = (2 * (m + 1) + d - 2) *
              ((2 * (m + 1) + d - 2 * m) * (2 * (m + 1) + d) ^ m) := by ring
        _ ≤ (2 * (m + 1) + d - 2) *
              ((2 * (m + 1) + d) * (2 * (m + 1) + d - 2) ^ m) := Nat.mul_le_mul_left _ ih
        _ = (2 * (m + 1) + d) * (2 * (m + 1) + d - 2) ^ (m + 1) := by
            rw [pow_succ']; ring
    · have hzero : q - 2 * (m + 1) = 0 := by omega
      simp [hzero]

/-- For $n \ge 3$ and $q \ge 4 (n - 2)$, the two-prefix construction gives
$q^{n - 2} \le 2 (q - 2)^{n - 2} \le C(n - 1, q)$. -/
theorem pow_sub_two_le_maxFixedCodeSize_pred {n q : ℕ} (hn : 3 ≤ n) (hq : 4 * (n - 2) ≤ q) :
    q ^ (n - 2) ≤ maxFixedCodeSize (n - 1) q := by
  have hq_pos : 0 < q := by omega
  have hpow : q ^ (n - 2) ≤ 2 * (q - 2) ^ (n - 2) := by
    have hq_le : q ≤ 2 * (q - 2 * (n - 2)) := by omega
    have h1 : q * q ^ (n - 2) ≤ q * (2 * (q - 2) ^ (n - 2)) := by
      calc
        q * q ^ (n - 2) ≤ (2 * (q - 2 * (n - 2))) * q ^ (n - 2) :=
          Nat.mul_le_mul_right _ hq_le
        _ = 2 * ((q - 2 * (n - 2)) * q ^ (n - 2)) := by ring
        _ ≤ 2 * (q * (q - 2) ^ (n - 2)) :=
          Nat.mul_le_mul_left _ (sub_two_mul_pow_le_mul_sub_two_pow (n - 2) q)
        _ = q * (2 * (q - 2) ^ (n - 2)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hq_pos
  have hcode : 2 * (q - 2) ^ (n - 2) ≤ maxFixedCodeSize (n - 1) q := by
    simpa [Nat.sub_sub] using
      mul_pow_le_maxFixedCodeSize (m := n - 1) (k := 2) (by omega) (by omega)
  exact hpow.trans hcode

/-- **Joint non-vacuity of Theorem 4**: For every $n \ge 2$ and every $q \ge 2^{n + 1}$,
$C(n - 1, q) < C(n, q)$, so the cardinality range $(C(n - 1, q), C(n, q)]$ is nonempty. -/
theorem maxFixedCodeSize_pred_lt_maxFixedCodeSize {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ^ (n + 1) ≤ q) :
    maxFixedCodeSize (n - 1) q < maxFixedCodeSize n q := by
  have hk_le : 2 ^ n ≤ q := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hq
  have hq_le_two : q ≤ 2 * (q - 2 ^ n) := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    omega
  have hq_pos : 0 < q := lt_of_lt_of_le (Nat.pow_pos (by omega)) hq
  have hpow_le : q ^ (n - 1) ≤ (2 * (q - 2 ^ n)) ^ (n - 1) :=
    Nat.pow_le_pow_left hq_le_two (n - 1)
  have h2pow : 2 * (2 * (q - 2 ^ n)) ^ (n - 1) = 2 ^ n * (q - 2 ^ n) ^ (n - 1) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  calc
    maxFixedCodeSize (n - 1) q ≤ q ^ (n - 1) := maxFixedCodeSize_le_pow (n - 1) q
    _ < 2 * q ^ (n - 1) := by have := Nat.pow_pos hq_pos (n := n - 1); omega
    _ ≤ 2 * (2 * (q - 2 ^ n)) ^ (n - 1) := Nat.mul_le_mul_left 2 hpow_le
    _ = 2 ^ n * (q - 2 ^ n) ^ (n - 1) := h2pow
    _ ≤ maxFixedCodeSize n q := mul_pow_le_maxFixedCodeSize (by omega) hk_le

/-- **Effective Eq. (6) of Theorem 4**: For every $n \ge 2$, every $q \ge 2$ with
$4 (n - 2) \le q$, and every cardinality $c$ with $C(n - 1, q) < c \le C(n, q)$, the minimum
average codeword length satisfies the literal strict lower bound
$n - 2 < \mathrm{minAvgCodeLength}(n, q, c) \le n$. -/
theorem sub_two_lt_minAvgCodeLength {n q c : ℕ} (hn : 2 ≤ n) (hq2 : 2 ≤ q)
    (hq : 4 * (n - 2) ≤ q) (hlo : maxFixedCodeSize (n - 1) q < c)
    (hhi : c ≤ maxFixedCodeSize n q) :
    ((n - 2 : ℕ) : ℝ) < minAvgCodeLength n q c ∧ minAvgCodeLength n q c ≤ n := by
  have hc_pos : 1 ≤ c := by omega
  have hle_n := minAvgCodeLength_le_n hn hc_pos hhi
  refine ⟨?_, hle_n⟩
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨S, hS, hcard, hmin⟩ := exists_avgCodeLength_eq_minAvgCodeLength le_rfl hhi
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h2 : (2 : ℝ) ≤ minAvgCodeLength 2 q c :=
      hmin ▸ two_le_avgCodeLength_of_isVarLenCode hS.1 hne
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) h2
  · have hpow_lt : q ^ (n - 2) < c :=
      (pow_sub_two_le_maxFixedCodeSize_pred hn3 hq).trans_lt hlo
    have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hlog_lt : ((n - 2 : ℕ) : ℝ) < Real.logb q c := by
      have hlhs : ((n - 2 : ℕ) : ℝ) = Real.logb q ((q ^ (n - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq_gt1, mul_one]
      rw [hlhs]
      exact Real.logb_lt_logb hq_gt1 (by exact_mod_cast Nat.pow_pos (by omega : 0 < q))
        (by exact_mod_cast hpow_lt)
    exact hlog_lt.trans_le (logb_card_le_minAvgCodeLength hn hq2 hc_pos hhi)

/-- **Theorem 4 (`\label{thm:L}`, Eq. (6) asymptotic bounds as $q \to \infty$)**:
For every $n \ge 2$, eventually for all $q$ as $q \to \infty$:
1) the cardinality range $(C(n - 1, q), C(n, q)]$ is nonempty;
2) every cardinality $c$ satisfying $C(n - 1, q) < c \le C(n, q)$ obeys the literal Eq. (6) bounds
   $n - 2 < \mathrm{minAvgCodeLength}(n, q, c) \le n$ (and hence $n - 2 \le L \le n$ and
   $n - 2 \le \lceil L \rceil \le n$). -/
theorem eventually_minAvgCodeLength_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ q : ℕ in atTop,
      (∃ c : ℕ, maxFixedCodeSize (n - 1) q < c ∧ c ≤ maxFixedCodeSize n q) ∧
        ∀ c : ℕ, maxFixedCodeSize (n - 1) q < c → c ≤ maxFixedCodeSize n q →
          ((n - 2 : ℕ) : ℝ) < minAvgCodeLength n q c ∧
            minAvgCodeLength n q c ≤ n ∧
            n - 2 ≤ ⌈minAvgCodeLength n q c⌉₊ ∧
            ⌈minAvgCodeLength n q c⌉₊ ≤ n := by
  filter_upwards [eventually_ge_atTop (max (2 ^ (n + 1)) (4 * (n - 2)))] with q hq
  have hq_pow : 2 ^ (n + 1) ≤ q := le_trans (le_max_left _ _) hq
  have hq_4 : 4 * (n - 2) ≤ q := le_trans (le_max_right _ _) hq
  have h2le : 2 ^ 3 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2 : 2 ≤ q := by omega
  refine ⟨⟨maxFixedCodeSize n q, maxFixedCodeSize_pred_lt_maxFixedCodeSize hn hq_pow, le_rfl⟩,
    fun c hlo hhi ↦ ?_⟩
  obtain ⟨hlt, hle⟩ := sub_two_lt_minAvgCodeLength hn hq2 hq_4 hlo hhi
  exact ⟨hlt, hle, (Nat.lt_ceil.mpr hlt).le, Nat.ceil_le.mpr hle⟩

end TheoremFour

end Papers.arxiv_2402_18896

end
