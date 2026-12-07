module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Decoding
   Analog Subspace Codes: Algorithms for Character-Polynomial Codes", arXiv:2407.03606 (v3),
   https://arxiv.org/abs/2407.03606v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.Coding.GuruswamiSudan
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2407_03606.CPCode

/-!
# Probabilistic Analysis of List Decoding for Character-Polynomial Codes

This module formalizes Section 4 of Samin Riasat and Hessam Mahdavifar,
*Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes* (`arXiv:2407.03606v3`,
lines 822–1273).

## Main declarations

* `Papers.arxiv_2407_03606.falseDecodeSet`, `Papers.arxiv_2407_03606.nonCasualSet`,
  `Papers.arxiv_2407_03606.card_nonCasual_eq_card_falseDecodeSet`,
  `Papers.arxiv_2407_03606.falseDecodeCount`, `Papers.arxiv_2407_03606.avgNonCasualCodewords`,
  `Papers.arxiv_2407_03606.falseDecodeProb`,
  `Papers.arxiv_2407_03606.falseDecodeProb_le_avgNonCasualCodewords`,
  `Papers.arxiv_2407_03606.falseDecodeProb_eq_avgNonCasualCodewords_of_two_mul_lt`:
  non-casual codeword counts, $\bar{\ell}_{\mathcal{C}}(w, t)$, $P_{\mathcal{C}}(w, t)$, and
  bounded-distance list-decoding bounds.
* `Papers.arxiv_2407_03606.gsAsymptoticRadius_nonneg`,
  `Papers.arxiv_2407_03606.exists_gsDecodingRadius_stabilizes`,
  `Papers.arxiv_2407_03606.falseDecodeCount_mono`,
  `Papers.arxiv_2407_03606.avgNonCasualCodewords_mono`,
  `Papers.arxiv_2407_03606.cpQuotGRSCode_falseDecodeProb_le_grsCode_avgNonCasualCodewords`:
  stabilization of $t_s$ to $t_\infty$ and subcode comparison (`\eqref{eq:bound1}`).
* `Papers.arxiv_2407_03606.avgNonCasualCodewords_le_of_le_hammingMinDist`,
  `Papers.arxiv_2407_03606.mceliece_sum_le_binomLeTailProb`,
  `Papers.arxiv_2407_03606.avgNonCasualCodewords_le_binomLeTailProb`,
  `Papers.arxiv_2407_03606.binomLeTailProb_mul_le_chernoff`,
  `Papers.arxiv_2407_03606.chernoff_le_jensen`:
  McEliece–Swanson MDS bound (`\eqref{eq:mceliece1}`), binomial tail, Chernoff
  (`\eqref{eq:chernoff}`), and Jensen entropy (`\eqref{eq:jensen}`) bounds.
* `Papers.arxiv_2407_03606.tendsto_asymptotic_exponent_atBot`,
  `Papers.arxiv_2407_03606.tendsto_line1085_formula_atBot`,
  `Papers.arxiv_2407_03606.tendsto_two_pow_div_rpow_asymptotic_zero`,
  `Papers.arxiv_2407_03606.tendsto_cpQuotGRSCode_avgNonCasualCodewords_zero`:
  asymptotic $n \to \infty$ decay to `0` at any fixed rate $R \in (0, 1)$.
* `Papers.arxiv_2407_03606.gsDecodingRadius_four_three_one_neg`,
  `Papers.arxiv_2407_03606.gsDecodingRadius_two_two_one_neg`,
  `Papers.arxiv_2407_03606.gsAsymptoticRadius_two_two`,
  `Papers.arxiv_2407_03606.bound2_zmod3_counterexample`,
  `Papers.arxiv_2407_03606.bound2_gf4_counterexample`:
  compiling counterexamples for source discrepancies.

## Source correspondence

- Specification: `update.tex` (`arXiv:2407.03606v3`), Section 4
  (lines 822–1273): `\label{thm:CPlist}`, `\eqref{eq:bound1}`, `\eqref{eq:mceliece1}`,
  `\eqref{eq:chernoff}`, `\eqref{eq:jensen}`, and lines 1053–1095.

## Formalization Notes

1. Line 914 (`arXiv:2407.03606v3`): the text states that $t_1, t_2, \dots$ is a bounded
   non-decreasing sequence of positive integers. For $1 \le k \le n$,
   $t_s = n - 1 - \lfloor \sqrt{(k - 1) n (1 + 1 / s)} \rfloor$ can be negative for small $s$
   ($t_1 = -1$ at $n = 4, k = 3, s = 1$, `gsDecodingRadius_four_three_one_neg`) and can stabilize at
   $0$ ($t_1 = -1$ and $t_s \le t_\infty = 0$ for all $s \ge 1$ at $n = 2, k = 2$,
   `gsDecodingRadius_two_two_one_neg`, `gsAsymptoticRadius_two_two`). Truncating via `.toNat`
   preserves monotonicity and stabilization to `(TauCeti.gsAsymptoticRadius n k).toNat`.
2. `\eqref{eq:bound2}` (`arXiv:2407.03606v3`, lines 962–971): the random-coding heuristic
   $\bar{\ell}_{\mathcal{C}}(w, t_s)
     = q^{-1 - \lfloor k / p \rfloor} \bar{\ell}_{\mathcal{C}'}(w, t_s)$
   is used to write $P_{\mathcal{C}}(w, t) \le q^{-1 - \lfloor k / p \rfloor}
   \bar{\ell}_{\mathcal{C}'}(w, t)$, which fails in general even at $t = t_\infty$: over
   $\mathbb{F}_3$ ($q = p = 3, n = 2, k = 1, w = 1, t = 1$), $P_{\mathcal{C}}(1, 1) = 1 > 1 / 3$
   (`bound2_zmod3_counterexample`); over $\mathbb{F}_4$ ($q = 4, p = 2, n = 3, k = 2, w = 2,
   t = 1$, $\mathcal{C} \subsetneq \mathcal{C}'$), $P_{\mathcal{C}}(2, 1) = 1 / 3 > 5 / 24 \ge
   4^{-1 - \lfloor 2 / 2 \rfloor} \bar{\ell}_{\mathcal{C}'}(2, 1)$ (`bound2_gf4_counterexample`).
   The unconditional subcode bound `\eqref{eq:bound1}` still yields the $n \to \infty$ decay to `0`.
-/

@[expose] public section

open Filter Finset Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2407_03606

noncomputable section

/-! ### 1. Non-Casual Codewords, Average List Size, and False-Decoding Probability -/

section NonCasualCodewords

private lemma hammingDist_sub_left_eq_hammingDist_add_right {F ι : Type*} [AddCommGroup F]
    [DecidableEq F] [Fintype ι] (c c₀ u : ι → F) :
    hammingDist (c - c₀) u = hammingDist c (c₀ + u) := by
  simp only [hammingDist]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.add_apply, ne_eq]
  simp [sub_eq_iff_eq_add, add_comm]

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The set $B_{\mathcal{C}}(u, t) =
\{c \in \mathcal{C} \setminus \{0\} : d_{\mathrm{H}}(c, u) \le t\}$
of nonzero codewords within Hamming distance `t` of `u`. -/
def falseDecodeSet (C : Submodule F (ι → F)) (u : ι → F) (t : ℕ) : Finset (ι → F) := by
  classical
  exact Finset.univ.filter fun c ↦ c ∈ C ∧ c ≠ 0 ∧ hammingDist c u ≤ t

/-- Defining equation for `falseDecodeSet`. -/
theorem falseDecodeSet_def (C : Submodule F (ι → F)) (u : ι → F) (t : ℕ) :
    falseDecodeSet C u t =
      (by classical exact Finset.univ.filter fun c ↦ c ∈ C ∧ c ≠ 0 ∧ hammingDist c u ≤ t) :=
  (rfl)

/-- Membership characterization for `falseDecodeSet`. -/
@[simp, grind =]
theorem mem_falseDecodeSet {C : Submodule F (ι → F)} {u c : ι → F} {t : ℕ} :
    c ∈ falseDecodeSet C u t ↔ c ∈ C ∧ c ≠ 0 ∧ hammingDist c u ≤ t := by
  classical
  simp [falseDecodeSet]

/-- The set $\{c \in \mathcal{C} : c \ne c_0 \land d_{\mathrm{H}}(c, y) \le t\}$ of non-casual
codewords within Hamming distance `t` of `y` when `c₀` was transmitted. -/
def nonCasualSet (C : Submodule F (ι → F)) (c₀ y : ι → F) (t : ℕ) : Finset (ι → F) := by
  classical
  exact Finset.univ.filter fun c ↦ c ∈ C ∧ c ≠ c₀ ∧ hammingDist c y ≤ t

/-- Membership characterization for `nonCasualSet`. -/
@[simp, grind =]
theorem mem_nonCasualSet {C : Submodule F (ι → F)} {c₀ y c : ι → F} {t : ℕ} :
    c ∈ nonCasualSet C c₀ y t ↔ c ∈ C ∧ c ≠ c₀ ∧ hammingDist c y ≤ t := by
  classical
  simp [nonCasualSet]

/-- At `c₀ = 0`, `nonCasualSet C 0 u t` reduces to `falseDecodeSet C u t`. -/
@[simp]
theorem nonCasualSet_zero_eq_falseDecodeSet (C : Submodule F (ι → F)) (u : ι → F) (t : ℕ) :
    nonCasualSet C 0 u t = falseDecodeSet C u t := by ext c; simp

/-- Translation invariance of non-casual codeword counts: for any `c₀ ∈ C`, the number of
codewords `c ∈ C` with `c ≠ c₀` within Hamming distance `t` of `c₀ + u` equals
`(falseDecodeSet C u t).card`. -/
theorem card_nonCasualSet_eq_card_falseDecodeSet {C : Submodule F (ι → F)} {c₀ : ι → F}
    (hc₀ : c₀ ∈ C) (u : ι → F) (t : ℕ) :
    (nonCasualSet C c₀ (c₀ + u) t).card = (falseDecodeSet C u t).card := by
  refine Finset.card_bij (fun c _ ↦ c - c₀) ?_ ?_ ?_
  · intro c hc; rw [mem_nonCasualSet] at hc; rw [mem_falseDecodeSet]
    exact ⟨C.sub_mem hc.1 hc₀, sub_ne_zero.mpr hc.2.1,
      (hammingDist_sub_left_eq_hammingDist_add_right c c₀ u).trans_le hc.2.2⟩
  · intro _ _ _ _ h; exact sub_left_inj.mp h
  · intro c' hc'; rw [mem_falseDecodeSet] at hc'
    refine ⟨c' + c₀, ?_, add_sub_cancel_right c' c₀⟩; rw [mem_nonCasualSet]
    refine ⟨C.add_mem hc'.1 hc₀, fun heq ↦ hc'.2.1 (by simpa using congrArg (· - c₀) heq), ?_⟩
    rw [add_comm c' c₀, ← hammingDist_sub_left_eq_hammingDist_add_right]; simpa using hc'.2.2

/-- Explicit `Finset.filter` form of translation invariance for non-casual codeword counts. -/
theorem card_nonCasual_eq_card_falseDecodeSet {C : Submodule F (ι → F)} {c₀ : ι → F}
    (hc₀ : c₀ ∈ C) (u : ι → F) (t : ℕ) [DecidablePred (· ∈ C)] :
    (Finset.univ.filter fun c ↦ c ∈ C ∧ c ≠ c₀ ∧ hammingDist c (c₀ + u) ≤ t).card =
      (falseDecodeSet C u t).card := by
  rw [show (Finset.univ.filter fun c ↦ c ∈ C ∧ c ≠ c₀ ∧ hammingDist c (c₀ + u) ≤ t) =
      nonCasualSet C c₀ (c₀ + u) t by ext c; simp,
    card_nonCasualSet_eq_card_falseDecodeSet hc₀ u t]

/-- Total multiplicity-weighted count
$D_{\mathcal{C}}(w, t) = \sum_{\mathrm{wt}(u) = w} |B_{\mathcal{C}}(u, t)|$
of falsely decodable error patterns of Hamming weight `w` at decoding radius `t`. -/
def falseDecodeCount (C : Submodule F (ι → F)) (w t : ℕ) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : ι → F ↦ hammingNorm u = w), (falseDecodeSet C u t).card

/-- Defining equation for `falseDecodeCount`. -/
theorem falseDecodeCount_def (C : Submodule F (ι → F)) (w t : ℕ) :
    falseDecodeCount C w t =
      ∑ u ∈ Finset.univ.filter (fun u : ι → F ↦ hammingNorm u = w), (falseDecodeSet C u t).card :=
  (rfl)

/-- The set of vectors in `ι → F` of Hamming weight `w` coincides with
`TauCeti.hammingSphere 0 w`. -/
theorem filter_hammingNorm_eq_hammingSphere (w : ℕ) :
    (Finset.univ.filter fun u : ι → F ↦ hammingNorm u = w) =
      TauCeti.hammingSphere (0 : ι → F) w := by ext u; simp [TauCeti.mem_hammingSphere]

/-- Exact cardinality $\binom{n}{w}(q - 1)^w$ of the set of vectors in `ι → F` of Hamming weight
`w`. -/
theorem card_filter_hammingNorm_eq (w : ℕ) :
    (Finset.univ.filter fun u : ι → F ↦ hammingNorm u = w).card =
      (Fintype.card ι).choose w * (Fintype.card F - 1) ^ w := by
  rw [filter_hammingNorm_eq_hammingSphere, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def]

/-- Average number
$\bar{\ell}_{\mathcal{C}}(w, t) = \frac{D_{\mathcal{C}}(w, t)}{\binom{n}{w}(q - 1)^w}$
of non-casual codewords in the decoding sphere of radius `t` over all weight-`w` errors. -/
def avgNonCasualCodewords (C : Submodule F (ι → F)) (w t : ℕ) : ℝ :=
  (falseDecodeCount C w t : ℝ) / (((Fintype.card ι).choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w)

/-- Defining equation for `avgNonCasualCodewords`. -/
theorem avgNonCasualCodewords_def (C : Submodule F (ι → F)) (w t : ℕ) :
    avgNonCasualCodewords C w t =
      (falseDecodeCount C w t : ℝ) /
        (((Fintype.card ι).choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w) := (rfl)

/-- Denominator identity rewriting `avgNonCasualCodewords` with a natural-number cast
denominator. -/
theorem avgNonCasualCodewords_eq_div_natCast (C : Submodule F (ι → F)) (w t : ℕ) :
    avgNonCasualCodewords C w t =
      (falseDecodeCount C w t : ℝ) /
        (((Fintype.card ι).choose w * (Fintype.card F - 1) ^ w : ℕ) : ℝ) := by
  rw [avgNonCasualCodewords_def]; congr 1; push_cast [Nat.cast_sub Fintype.card_pos]; rfl

/-- Probability $P_{\mathcal{C}}(w, t)$ that there exists at least one non-casual codeword within
Hamming distance `t` of the received word when the error vector has Hamming weight `w`. -/
def falseDecodeProb (C : Submodule F (ι → F)) (w t : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun u : ι → F ↦
      hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty).card : ℝ) /
    (((Fintype.card ι).choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w)

/-- Defining equation for `falseDecodeProb`. -/
theorem falseDecodeProb_def (C : Submodule F (ι → F)) (w t : ℕ) :
    falseDecodeProb C w t =
      (by classical
        exact ((Finset.univ.filter fun u : ι → F ↦
            hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty).card : ℝ) /
          (((Fintype.card ι).choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w)) := (rfl)

/-- Denominator identity rewriting `falseDecodeProb` with a natural-number cast denominator. -/
theorem falseDecodeProb_eq_div_natCast (C : Submodule F (ι → F)) (w t : ℕ) :
    falseDecodeProb C w t =
      (by classical
        exact ((Finset.univ.filter fun u : ι → F ↦
            hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty).card : ℝ) /
          (((Fintype.card ι).choose w * (Fintype.card F - 1) ^ w : ℕ) : ℝ)) := by
  classical
  rw [falseDecodeProb_def]; congr 1; push_cast [Nat.cast_sub Fintype.card_pos]; rfl

/-- `avgNonCasualCodewords C w t` is always nonnegative. -/
theorem avgNonCasualCodewords_nonneg (C : Submodule F (ι → F)) (w t : ℕ) :
    0 ≤ avgNonCasualCodewords C w t := by
  rw [avgNonCasualCodewords_eq_div_natCast]; positivity

/-- `falseDecodeProb C w t` is always nonnegative. -/
theorem falseDecodeProb_nonneg (C : Submodule F (ι → F)) (w t : ℕ) :
    0 ≤ falseDecodeProb C w t := by
  classical
  rw [falseDecodeProb_eq_div_natCast]; positivity

/-- `falseDecodeProb C w t` never exceeds `1`. -/
theorem falseDecodeProb_le_one (C : Submodule F (ι → F)) (w t : ℕ) :
    falseDecodeProb C w t ≤ 1 := by
  classical
  rw [falseDecodeProb_eq_div_natCast]
  have hsub : (Finset.univ.filter fun u : ι → F ↦
      hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty) ⊆
      Finset.univ.filter fun u : ι → F ↦ hammingNorm u = w := by
    intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (card_filter_hammingNorm_eq w)))
    (Nat.cast_nonneg _)

/-- For all `w` and `t`, the false-decoding probability is bounded above by the average number of
non-casual codewords: $P_{\mathcal{C}}(w, t) \le \bar{\ell}_{\mathcal{C}}(w, t)$. -/
theorem falseDecodeProb_le_avgNonCasualCodewords (C : Submodule F (ι → F)) (w t : ℕ) :
    falseDecodeProb C w t ≤ avgNonCasualCodewords C w t := by
  classical
  rw [falseDecodeProb_eq_div_natCast, avgNonCasualCodewords_eq_div_natCast]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  let Sw : Finset (ι → F) := Finset.univ.filter fun u ↦ hammingNorm u = w
  have hfilt : (Finset.univ.filter fun u : ι → F ↦
      hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty) =
      Sw.filter (fun u ↦ (falseDecodeSet C u t).Nonempty) := by ext u; simp [Sw]
  rw [hfilt, falseDecodeCount_def]
  calc (Sw.filter fun u ↦ (falseDecodeSet C u t).Nonempty).card
      = ∑ _u ∈ Sw.filter (fun u ↦ (falseDecodeSet C u t).Nonempty), 1 := by simp
    _ ≤ ∑ u ∈ Sw.filter (fun u ↦ (falseDecodeSet C u t).Nonempty),
          (falseDecodeSet C u t).card :=
        Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u ∈ Sw, (falseDecodeSet C u t).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Below the half-minimum-distance threshold (`2 * t < d`), every decoding ball contains at most
one nonzero codeword. -/
theorem card_falseDecodeSet_le_one_of_two_mul_lt {C : Submodule F (ι → F)} {t : ℕ}
    (ht : 2 * t < (C : Set (ι → F)).hammingMinDist) (u : ι → F) :
    (falseDecodeSet C u t).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
  rw [mem_falseDecodeSet] at hc₁ hc₂
  exact TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
    (t := t) (by omega) hc₁.1 hc₂.1
    ((TauCeti.mem_hammingBall (x := c₁) (y := u)).mpr hc₁.2.2)
    ((TauCeti.mem_hammingBall (x := c₂) (y := u)).mpr hc₂.2.2)

/-- Below the half-minimum-distance threshold (`2 * t < d`), the false-decoding probability equals
the average number of non-casual codewords:
$P_{\mathcal{C}}(w, t) = \bar{\ell}_{\mathcal{C}}(w, t)$. -/
theorem falseDecodeProb_eq_avgNonCasualCodewords_of_two_mul_lt {C : Submodule F (ι → F)} {t : ℕ}
    (ht : 2 * t < (C : Set (ι → F)).hammingMinDist) (w : ℕ) :
    falseDecodeProb C w t = avgNonCasualCodewords C w t := by
  classical
  rw [falseDecodeProb_eq_div_natCast, avgNonCasualCodewords_eq_div_natCast, falseDecodeCount_def,
    show (Finset.univ.filter fun u : ι → F ↦
        hammingNorm u = w ∧ (falseDecodeSet C u t).Nonempty) =
      (Finset.univ.filter fun u : ι → F ↦ hammingNorm u = w).filter
        (fun u ↦ (falseDecodeSet C u t).Nonempty) by ext u; simp,
    Finset.card_filter]
  congr 2
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hne
  · have hle := card_falseDecodeSet_le_one_of_two_mul_lt ht u
    have hge := Finset.card_pos.mpr hne; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

end NonCasualCodewords

/-! ### 2. Decoding Radius Stabilization, Subcode Comparison, and Radius Erratum -/

section RadiusAndSubcode

/-- For `1 ≤ k ≤ n`, the asymptotic Guruswami–Sudan decoding radius
$t_\infty = n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor$ is nonnegative. -/
theorem gsAsymptoticRadius_nonneg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ TauCeti.gsAsymptoticRadius n k := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hprod : ((k - 1) * n : ℕ) < n ^ 2 := by
    simpa [sq] using Nat.mul_lt_mul_of_pos_right (by omega : k - 1 < n) hn1
  have hsqrt : Real.sqrt (((k - 1) * n : ℕ) : ℝ) < (n : ℝ) :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hprod)
  have hfl : ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ < (n : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hsqrt)
  rw [TauCeti.gsAsymptoticRadius_def]; omega

/-- Monotonicity of `TauCeti.gsDecodingRadius n k s` for `1 ≤ s₁ ≤ s₂`. -/
theorem gsDecodingRadius_le_of_le {n k s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    TauCeti.gsDecodingRadius n k s₁ ≤ TauCeti.gsDecodingRadius n k s₂ :=
  TauCeti.gsDecodingRadius_mono hs₁ hle

/-- Monotonicity of the truncated natural-number decoding radius
`(TauCeti.gsDecodingRadius n k s).toNat` for `1 ≤ s₁ ≤ s₂`. -/
theorem gsDecodingRadius_toNat_le_of_le {n k s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    (TauCeti.gsDecodingRadius n k s₁).toNat ≤ (TauCeti.gsDecodingRadius n k s₂).toNat :=
  Int.toNat_le_toNat (TauCeti.gsDecodingRadius_mono hs₁ hle)

/-- For every `s ≥ 1`, `(TauCeti.gsDecodingRadius n k s).toNat` is bounded above by
`(TauCeti.gsAsymptoticRadius n k).toNat`. -/
theorem gsDecodingRadius_toNat_le_gsAsymptoticRadius_toNat {n k s : ℕ} (hs : 1 ≤ s) :
    (TauCeti.gsDecodingRadius n k s).toNat ≤ (TauCeti.gsAsymptoticRadius n k).toNat :=
  Int.toNat_le_toNat (TauCeti.gsDecodingRadius_le_gsAsymptoticRadius hs)

/-- Stabilization of the Guruswami–Sudan decoding radius sequence: there exists `s₀ ≥ 1` such that
`TauCeti.gsDecodingRadius n k s = TauCeti.gsAsymptoticRadius n k` for all `s ≥ s₀`. -/
theorem exists_gsDecodingRadius_stabilizes (n k : ℕ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧
      ∀ s : ℕ, s₀ ≤ s → TauCeti.gsDecodingRadius n k s = TauCeti.gsAsymptoticRadius n k :=
  ⟨(k - 1) * n + 1, by omega, fun _ hs ↦
    TauCeti.gsDecodingRadius_eq_gsAsymptoticRadius_of_gt (by omega)⟩

/-- Stabilization of the truncated natural-number decoding radius
`(TauCeti.gsDecodingRadius n k s).toNat` to `(TauCeti.gsAsymptoticRadius n k).toNat`. -/
theorem exists_gsDecodingRadius_toNat_stabilizes (n k : ℕ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧
      ∀ s : ℕ, s₀ ≤ s →
        (TauCeti.gsDecodingRadius n k s).toNat = (TauCeti.gsAsymptoticRadius n k).toNat := by
  obtain ⟨s₀, hs₀, hstab⟩ := exists_gsDecodingRadius_stabilizes n k
  exact ⟨s₀, hs₀, fun s hs ↦ by rw [hstab s hs]⟩

/-- For `1 ≤ n`, `(TauCeti.gsDecodingRadius n k s).toNat` never exceeds `n - 1`. -/
theorem gsDecodingRadius_toNat_le_pred {n k s : ℕ} (hn : 1 ≤ n) :
    (TauCeti.gsDecodingRadius n k s).toNat ≤ n - 1 := by
  have hpos : 1 ≤ TauCeti.gsDecodingThreshold n k s := by
    rw [TauCeti.gsDecodingThreshold_def]; exact Nat.le_add_left 1 _
  rw [TauCeti.gsDecodingRadius_def]; omega

/-- For `1 ≤ n`, `(TauCeti.gsAsymptoticRadius n k).toNat` never exceeds `n - 1`. -/
theorem gsAsymptoticRadius_toNat_le_pred {n k : ℕ} (hn : 1 ≤ n) :
    (TauCeti.gsAsymptoticRadius n k).toNat ≤ n - 1 := by
  rw [TauCeti.gsAsymptoticRadius_def]
  have hfl : 0 ≤ ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ := Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  omega

/-- Explicit `ℕ` formula for `(TauCeti.gsAsymptoticRadius n k).toNat` when `1 ≤ k ≤ n`. -/
theorem gsAsymptoticRadius_toNat_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (TauCeti.gsAsymptoticRadius n k).toNat =
      n - 1 - Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) := by
  have hnn := gsAsymptoticRadius_nonneg hk1 hkn
  have hfl : ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ =
      (Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) : ℤ) :=
    (Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)).symm
  rw [TauCeti.gsAsymptoticRadius_def, hfl] at hnn ⊢; omega

/-- For `1 ≤ k ≤ n`, `k + (TauCeti.gsAsymptoticRadius n k).toNat ≤ n`, and the slack
`n - k - (TauCeti.gsAsymptoticRadius n k).toNat` equals
`Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) - (k - 1)`. -/
theorem add_gsAsymptoticRadius_toNat_le_and_sub_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k + (TauCeti.gsAsymptoticRadius n k).toNat ≤ n ∧
      n - k - (TauCeti.gsAsymptoticRadius n k).toNat =
        Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) - (k - 1) := by
  have hfl_ge : k - 1 ≤ Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) := by
    refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (Real.le_sqrt_of_sq_le ?_)
    have hmul : (k - 1) ^ 2 ≤ (k - 1) * n := by
      rw [sq]; exact Nat.mul_le_mul_left (k - 1) (by omega)
    exact_mod_cast hmul
  have hnn := gsAsymptoticRadius_nonneg hk1 hkn
  have hfl_int : ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ =
      (Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) : ℤ) :=
    (Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)).symm
  rw [TauCeti.gsAsymptoticRadius_def, hfl_int] at hnn
  rw [gsAsymptoticRadius_toNat_eq hk1 hkn]; omega

/-- **Erratum counterexample (line 914)**: at `(n, k, s) = (4, 3, 1)` (corresponding to `q = 5`,
`n = q - 1 = 4`, `1 ≤ k < n`), the Guruswami–Sudan decoding radius is `t₁ = -1 < 0`, refuting the
claim that `t₁, t₂, …` is a sequence of positive integers. -/
theorem gsDecodingRadius_four_three_one_neg : TauCeti.gsDecodingRadius 4 3 1 = -1 := by
  have hwb : TauCeti.gsWeightBound 4 3 1 = 4 := by
    rw [TauCeti.gsWeightBound_def]
    have hrad : (((3 - 1) * 4 * 1 * (1 + 1) : ℕ) : ℝ) = (4 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]; exact Nat.floor_natCast 4
  rw [TauCeti.gsDecodingRadius_def, TauCeti.gsDecodingThreshold_def, hwb]; norm_num

/-- **Erratum counterexample (line 914)**: at `(n, k, s) = (2, 2, 1)` (corresponding to `q = 3`,
`n = q - 1 = 2`, `1 ≤ k ≤ n`), `t₁ = -1 < 0`. -/
theorem gsDecodingRadius_two_two_one_neg : TauCeti.gsDecodingRadius 2 2 1 = -1 := by
  have hwb : TauCeti.gsWeightBound 2 2 1 = 2 := by
    rw [TauCeti.gsWeightBound_def]
    have hrad : (((2 - 1) * 2 * 1 * (1 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]; exact Nat.floor_natCast 2
  rw [TauCeti.gsDecodingRadius_def, TauCeti.gsDecodingThreshold_def, hwb]; norm_num

/-- **Erratum counterexample (line 914)**: at `(n, k) = (2, 2)`, the limiting decoding radius is
`t_∞ = 0`, so `t_s ≤ 0` for every `s ≥ 1` and the sequence never reaches a positive integer. -/
theorem gsAsymptoticRadius_two_two : TauCeti.gsAsymptoticRadius 2 2 = 0 := by
  rw [TauCeti.gsAsymptoticRadius_def]
  have hge : (1 : ℝ) ≤ Real.sqrt (((2 - 1) * 2 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hlt : Real.sqrt (((2 - 1) * 2 : ℕ) : ℝ) < (1 : ℝ) + 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfl : ⌊Real.sqrt (((2 - 1) * 2 : ℕ) : ℝ)⌋ = 1 :=
    (Int.floor_eq_iff).mpr ⟨by exact_mod_cast hge, by exact_mod_cast hlt⟩
  rw [hfl]; norm_num

section Monotonicity

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- Monotonicity of `falseDecodeSet` in the code `C` and decoding radius `t`. -/
theorem falseDecodeSet_mono {C₁ C₂ : Submodule F (ι → F)} (hC : C₁ ≤ C₂) (u : ι → F)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    falseDecodeSet C₁ u t₁ ⊆ falseDecodeSet C₂ u t₂ := by
  intro c hc; rw [mem_falseDecodeSet] at hc ⊢; exact ⟨hC hc.1, hc.2.1, hc.2.2.trans ht⟩

/-- Monotonicity of `falseDecodeCount` in the code `C` and decoding radius `t`. -/
theorem falseDecodeCount_mono {C₁ C₂ : Submodule F (ι → F)} (hC : C₁ ≤ C₂) (w : ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    falseDecodeCount C₁ w t₁ ≤ falseDecodeCount C₂ w t₂ := by
  rw [falseDecodeCount_def, falseDecodeCount_def]
  exact Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (falseDecodeSet_mono hC u ht)

/-- Monotonicity of `avgNonCasualCodewords` in the code `C` and decoding radius `t`. -/
theorem avgNonCasualCodewords_mono {C₁ C₂ : Submodule F (ι → F)} (hC : C₁ ≤ C₂) (w : ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    avgNonCasualCodewords C₁ w t₁ ≤ avgNonCasualCodewords C₂ w t₂ := by
  rw [avgNonCasualCodewords_eq_div_natCast, avgNonCasualCodewords_eq_div_natCast]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (falseDecodeCount_mono hC w ht)) (Nat.cast_nonneg _)

/-- Combined comparison $P_{\mathcal{C}_1}(w, t) \le \bar{\ell}_{\mathcal{C}_1}(w, t) \le
\bar{\ell}_{\mathcal{C}_2}(w, t)$ for any subcode `C₁ ≤ C₂`. -/
theorem falseDecodeProb_le_avgNonCasualCodewords_of_le {C₁ C₂ : Submodule F (ι → F)}
    (hC : C₁ ≤ C₂) (w t : ℕ) :
    falseDecodeProb C₁ w t ≤ avgNonCasualCodewords C₁ w t ∧
      avgNonCasualCodewords C₁ w t ≤ avgNonCasualCodewords C₂ w t :=
  ⟨falseDecodeProb_le_avgNonCasualCodewords C₁ w t, avgNonCasualCodewords_mono hC w le_rfl⟩

end Monotonicity

/-- Subcode comparison bound for the CP-associated GRS subcode
$\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)') \le
\mathcal{C}' = \mathrm{GRS}(\mathcal{F}(k - 1, q))$ at decoding radius $t_s$:
$P_{\mathcal{C}}(w, t_s) \le \bar{\ell}_{\mathcal{C}}(w, t_s) \le
\bar{\ell}_{\mathcal{C}'}(w, t_s)$. -/
theorem cpQuotGRSCode_falseDecodeProb_le_grsCode_avgNonCasualCodewords
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (p k s w : ℕ)
    (α : Fin n → Fˣ) :
    falseDecodeProb (cpQuotGRSCode F p k α) w (TauCeti.gsDecodingRadius n k s).toNat ≤
        avgNonCasualCodewords (cpQuotGRSCode F p k α) w (TauCeti.gsDecodingRadius n k s).toNat ∧
      avgNonCasualCodewords (cpQuotGRSCode F p k α) w (TauCeti.gsDecodingRadius n k s).toNat ≤
        avgNonCasualCodewords (TauCeti.grsCode (fun i ↦ (α i : F)) α k) w
          (TauCeti.gsDecodingRadius n k s).toNat :=
  falseDecodeProb_le_avgNonCasualCodewords_of_le (cpQuotGRSCode_le_grsCode F p k α) w _

/-- Exact correspondence between `falseDecodeSet` of the ambient GRS code and nonzero polynomials
returned by `TauCeti.gsListDecode` whenever `α` is injective, `1 ≤ s`, and
`0 ≤ TauCeti.gsDecodingRadius n k s`. -/
theorem mem_falseDecodeSet_grsCode_iff_mem_gsListDecode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k s : ℕ}
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s) (hk : k ≤ n)
    (hr : 0 ≤ TauCeti.gsDecodingRadius n k s) (u : Fin n → F)
    (g : Polynomial.degreeLT F k) :
    TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k g ∈
        falseDecodeSet (TauCeti.grsCode (fun i ↦ (α i : F)) α k) u
          (TauCeti.gsDecodingRadius n k s).toNat ↔
      g ≠ 0 ∧ g ∈ TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s u := by
  have hα' : Function.Injective (fun i : Fin n ↦ (α i : F)) := fun _ _ h ↦ hα (Units.ext h)
  have ht : TauCeti.gsDecodingThreshold n k s ≤ n := by
    rw [TauCeti.gsDecodingRadius_def] at hr; omega
  have hrad : (TauCeti.gsDecodingRadius n k s).toNat = n - TauCeti.gsDecodingThreshold n k s := by
    rw [TauCeti.gsDecodingRadius_def]; omega
  have hinj := TauCeti.injective_grsEvalLinearMap hα' α (k := k) (by simpa using hk)
  rw [mem_falseDecodeSet, TauCeti.mem_gsListDecode_iff hα' α hs ht u g, hrad, hammingDist_comm]
  refine ⟨fun ⟨_, hg0, hdist⟩ ↦ ⟨fun h0 ↦ hg0 (by simp [h0]), hdist⟩, fun ⟨hg0, hdist⟩ ↦ ?_⟩
  refine ⟨?_, fun h0 ↦ hg0 (hinj (by simpa using h0)), hdist⟩
  rw [TauCeti.grsCode_def]; exact LinearMap.mem_range_self _ g

end RadiusAndSubcode

/-! ### 3. McEliece–Swanson MDS Bound, Chernoff Bound, and Jensen Entropy Bound -/

section McElieceAndChernoff

private def suppVec {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] (u : ι → F) : Finset ι :=
  Finset.univ.filter fun j ↦ u j ≠ 0

private def diffVec {F ι : Type*} [DecidableEq F] [Fintype ι] (c u : ι → F) : Finset ι :=
  Finset.univ.filter fun j ↦ c j ≠ u j

private lemma card_sdiff_add_card_sdiff_add_card_inter {ι : Type*} [DecidableEq ι]
    {W I S : Finset ι} (hS : S ⊆ W ∪ I) :
    (W \ S).card + (I \ S).card + ((W ∩ I) ∩ S).card + S.card = W.card + I.card := by
  have hWS : (W \ S).card + (W ∩ S).card = W.card := by
    rw [show W \ S = W \ (W ∩ S) by ext j; simp,
      Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hle := Finset.card_le_card (Finset.inter_subset_left : W ∩ S ⊆ W); omega
  have hIS : (I \ S).card + (I ∩ S).card = I.card := by
    rw [show I \ S = I \ (I ∩ S) by ext j; simp,
      Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hle := Finset.card_le_card (Finset.inter_subset_left : I ∩ S ⊆ I); omega
  have hunion : (W ∩ S) ∪ (I ∩ S) = S := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h, fun hj ↦ ?_⟩
    rcases Finset.mem_union.mp (hS hj) with hW | hI
    · exact Or.inl ⟨hW, hj⟩
    · exact Or.inr ⟨hI, hj⟩
  have hinter : (W ∩ S) ∩ (I ∩ S) = (W ∩ I) ∩ S := by ext j; simp only [Finset.mem_inter]; tauto
  have hinc := Finset.card_union_add_card_inter (W ∩ S) (I ∩ S)
  rw [hunion, hinter] at hinc; omega

private lemma card_fiber_le_pow {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C' : Submodule F (ι → F)) {n k w i : ℕ}
    (hd : n - k + 1 ≤ (C' : Set (ι → F)).hammingMinDist)
    (W I : Finset ι) (hW : W.card = w) (hI : I.card = i)
    (Fiber : Finset ((ι → F) × (ι → F)))
    (hFiber : ∀ p ∈ Fiber, p.1 ∈ C' ∧ p.1 ≠ 0 ∧ suppVec p.2 = W ∧ diffVec p.1 p.2 = I) :
    (Fintype.card F - 1) ^ (n - k) * Fiber.card ≤ (Fintype.card F - 1) ^ (w + i) := by
  classical
  rcases Fiber.eq_empty_or_nonempty with rfl | ⟨⟨c₀, u₀⟩, h₀⟩
  · simp
  · obtain ⟨hc₀, hc₀0, hu₀, hdiff₀⟩ := hFiber (c₀, u₀) h₀
    dsimp only at hc₀ hc₀0 hu₀ hdiff₀
    have hsupp_sub : suppVec c₀ ⊆ W ∪ I := by
      intro j hj
      have hcj : c₀ j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union]
      by_cases huj : u₀ j = 0
      · exact Or.inr (hdiff₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [huj]; exact hcj⟩)
      · exact Or.inl (hu₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj⟩)
    have hwt_c₀ : n - k + 1 ≤ (suppVec c₀).card :=
      hd.trans (Set.hammingMinDist_le_hammingNorm C'.zero_mem hc₀ hc₀0)
    have hnk_le : n - k ≤ (W ∪ I).card := by have := Finset.card_le_card hsupp_sub; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hnk_le
    let A : Finset ι := W \ S; let B : Finset ι := I \ S; let D : Finset ι := (W ∩ I) ∩ S
    have hcard_sum : A.card + B.card + D.card + (n - k) = w + i := by
      have h := card_sdiff_add_card_sdiff_add_card_inter hS_sub; rw [hW, hI, hS_card] at h; exact h
    let Φ : Fiber → (A → Fˣ) × (B → Fˣ) × (D → Fˣ) := fun p ↦
      (fun j ↦ Units.mk0 (p.1.2 j.1) (by
        have hj : j.1 ∈ suppVec p.1.2 := by
          rw [(hFiber p.1 p.2).2.2.1]; exact (Finset.mem_sdiff.mp j.2).1
        exact (Finset.mem_filter.mp hj).2),
       fun j ↦ Units.mk0 (p.1.2 j.1 - p.1.1 j.1) (by
        have hj : j.1 ∈ diffVec p.1.1 p.1.2 := by
          rw [(hFiber p.1 p.2).2.2.2]; exact (Finset.mem_sdiff.mp j.2).1
        exact sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm),
       fun j ↦ Units.mk0 (p.1.2 j.1) (by
        have hj : j.1 ∈ suppVec p.1.2 := by
          rw [(hFiber p.1 p.2).2.2.1]; exact (Finset.mem_inter.mp (Finset.mem_inter.mp j.2).1).1
        exact (Finset.mem_filter.mp hj).2))
    have hΦ_inj : Function.Injective Φ := by
      intro p₁ p₂ hΦ
      have hA : ∀ j : A, p₁.1.2 j.1 = p₂.1.2 j.1 := fun j ↦
        congrArg Units.val (congrFun (Prod.ext_iff.mp hΦ).1 j)
      have hB : ∀ j : B, p₁.1.2 j.1 - p₁.1.1 j.1 = p₂.1.2 j.1 - p₂.1.1 j.1 := fun j ↦
        congrArg Units.val (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hΦ).2).1 j)
      have hD : ∀ j : D, p₁.1.2 j.1 = p₂.1.2 j.1 := fun j ↦
        congrArg Units.val (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hΦ).2).2 j)
      obtain ⟨hc₁, _, hu₁, hd₁⟩ := hFiber p₁.1 p₁.2; obtain ⟨hc₂, _, hu₂, hd₂⟩ := hFiber p₂.1 p₂.2
      have not_diff : ∀ {c u : ι → F} (j : ι), diffVec c u = I → j ∉ I → c j = u j :=
        fun j hd hj ↦ by_contra fun hne ↦ hj (hd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have not_supp : ∀ {u : ι → F} (j : ι), suppVec u = W → j ∉ W → u j = 0 :=
        fun j hu hj ↦ by_contra fun hne ↦ hj (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hc_compl : ∀ j ∉ S, p₁.1.1 j = p₂.1.1 j := by
        intro j hjS
        by_cases hjW : j ∈ W
        · have hu_eq := hA ⟨j, Finset.mem_sdiff.mpr ⟨hjW, hjS⟩⟩
          by_cases hjI : j ∈ I
          · have hsub := hB ⟨j, Finset.mem_sdiff.mpr ⟨hjI, hjS⟩⟩
            rw [hu_eq] at hsub; exact sub_right_inj.mp hsub
          · rw [not_diff j hd₁ hjI, not_diff j hd₂ hjI, hu_eq]
        · have hu1_0 := not_supp j hu₁ hjW; have hu2_0 := not_supp j hu₂ hjW
          by_cases hjI : j ∈ I
          · have hsub := hB ⟨j, Finset.mem_sdiff.mpr ⟨hjI, hjS⟩⟩
            rw [hu1_0, hu2_0, zero_sub, zero_sub] at hsub; exact neg_inj.mp hsub
          · rw [not_diff j hd₁ hjI, not_diff j hd₂ hjI, hu1_0, hu2_0]
      have hsc : ((S : Set ι)ᶜ)ᶜ.ncard < (C' : Set (ι → F)).hammingMinDist := by
        rw [compl_compl, Set.ncard_coe_finset, hS_card]; omega
      have hc_eq : p₁.1.1 = p₂.1.1 := congrArg Subtype.val
        (@Set.injective_restrict_of_ncard_compl_lt_hammingMinDist ι (fun _ ↦ F) _ _
          (C' : Set (ι → F)) (S : Set ι)ᶜ hsc ⟨p₁.1.1, hc₁⟩ ⟨p₂.1.1, hc₂⟩
          (funext fun ⟨j, hj⟩ ↦ hc_compl j hj))
      have hu_eq : p₁.1.2 = p₂.1.2 := by
        ext j
        by_cases hjW : j ∈ W
        · by_cases hjI : j ∈ I
          · by_cases hjS : j ∈ S
            · exact hD ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hjW, hjI⟩, hjS⟩⟩
            · exact hA ⟨j, Finset.mem_sdiff.mpr ⟨hjW, hjS⟩⟩
          · rw [← not_diff j hd₁ hjI, ← not_diff j hd₂ hjI, hc_eq]
        · rw [not_supp j hu₁ hjW, not_supp j hu₂ hjW]
      exact Subtype.ext (Prod.ext hc_eq hu_eq)
    have hcard_le : Fiber.card ≤ (Fintype.card F - 1) ^ (A.card + B.card + D.card) := by
      have h := Fintype.card_le_of_injective Φ hΦ_inj
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_units] at h
      rwa [← pow_add, ← pow_add, ← add_assoc] at h
    calc (Fintype.card F - 1) ^ (n - k) * Fiber.card
        ≤ (Fintype.card F - 1) ^ (n - k) *
            (Fintype.card F - 1) ^ (A.card + B.card + D.card) := Nat.mul_le_mul_left _ hcard_le
      _ = (Fintype.card F - 1) ^ (w + i) := by rw [← pow_add, add_comm, hcard_sum]

/-- **McEliece–Swanson MDS bound**: for any linear code `C' ≤ ι → F` of length `n`, alphabet
size `q ≥ 2`, and minimum distance at least `n - k + 1`,
$$\bar{\ell}_{\mathcal{C}'}(w, t) \le \frac{1}{(q - 1)^{n - k}}
  \sum_{i = n - k + 1 - w}^{t} \binom{n}{i}(q - 1)^i.$$ -/
theorem avgNonCasualCodewords_le_of_le_hammingMinDist
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (C' : Submodule F (ι → F)) {n q k w : ℕ}
    (hn : Fintype.card ι = n) (hq : Fintype.card F = q)
    (hq2 : 2 ≤ q) (hd : n - k + 1 ≤ (C' : Set (ι → F)).hammingMinDist)
    (hw : w ≤ n) (t : ℕ) :
    avgNonCasualCodewords C' w t ≤
      (1 / ((q : ℝ) - 1) ^ (n - k)) *
        ∑ i ∈ Finset.Icc (n - k + 1 - w) t, ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i) := by
  classical
  let P : Finset ((ι → F) × (ι → F)) :=
    ((Finset.univ : Finset (ι → F)) ×ˢ (Finset.univ : Finset (ι → F))).filter
      fun p ↦ p.1 ∈ C' ∧ p.1 ≠ 0 ∧ hammingNorm p.2 = w ∧ hammingDist p.1 p.2 ≤ t
  let Sw : Finset (ι → F) := Finset.univ.filter fun u ↦ hammingNorm u = w
  have hP_count : P.card = falseDecodeCount C' w t := by
    rw [falseDecodeCount_def]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P) (t := Sw)
      (fun p hp ↦ by
        rw [Finset.mem_coe] at hp ⊢
        simp only [P, Sw, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2.2.1)
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huw : hammingNorm u = w := (Finset.mem_filter.mp hu).2
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rw [mem_falseDecodeSet]; exact ⟨hp.1.1, hp.1.2.1, hp.2 ▸ hp.1.2.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro c hc; rw [mem_falseDecodeSet] at hc; refine ⟨(c, u), ?_, rfl⟩; simp [P, hc, huw]
  have hP_dist : P.card = ∑ i ∈ Finset.Icc (n - k + 1 - w) (min t n),
      (P.filter fun p ↦ hammingDist p.1 p.2 = i).card := by
    refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
    rw [Finset.mem_coe] at hp ⊢
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_Icc]
    refine ⟨?_, le_min hp.2.2.2 (hn ▸ hammingDist_le_card_fintype)⟩
    have hwt : n - k + 1 ≤ hammingNorm p.1 :=
      hd.trans (Set.hammingMinDist_le_hammingNorm C'.zero_mem hp.1 hp.2.1)
    have htri : hammingNorm p.1 ≤ hammingDist p.1 p.2 + w := by
      have h := hammingDist_triangle p.1 p.2 0
      rw [hammingDist_zero_right, hammingDist_zero_right, hp.2.2.1] at h; exact h
    omega
  have hnat_bound :
      (q - 1) ^ (n - k) * falseDecodeCount C' w t ≤
        (n.choose w * (q - 1) ^ w) *
          ∑ i ∈ Finset.Icc (n - k + 1 - w) t, n.choose i * (q - 1) ^ i := by
    rw [← hP_count, hP_dist, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (min_le_left t n)))
    let Pi : Finset ((ι → F) × (ι → F)) := P.filter fun p ↦ hammingDist p.1 p.2 = i
    let PairsWI : Finset (Finset ι × Finset ι) :=
      (Finset.univ.powersetCard w) ×ˢ (Finset.univ.powersetCard i)
    have hPi_fib : Pi.card = ∑ wi ∈ PairsWI,
        (Pi.filter fun p ↦ (suppVec p.2, diffVec p.1 p.2) = wi).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
      rw [Finset.mem_coe] at hp ⊢
      simp only [Pi, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [PairsWI, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hp.1.2.2.1, hp.2⟩
    calc (q - 1) ^ (n - k) * Pi.card
        = ∑ wi ∈ PairsWI, (Fintype.card F - 1) ^ (n - k) *
            (Pi.filter fun p ↦ (suppVec p.2, diffVec p.1 p.2) = wi).card := by
          rw [hPi_fib, hq, Finset.mul_sum]
      _ ≤ ∑ _wi ∈ PairsWI, (q - 1) ^ (w + i) := by
          refine Finset.sum_le_sum fun wi hwi ↦ ?_
          simp only [PairsWI, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hwi
          rw [← hq]
          exact card_fiber_le_pow C' hd wi.1 wi.2 hwi.1 hwi.2 _ fun p hp ↦ by
            simp only [Pi, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Prod.ext_iff] at hp
            exact ⟨hp.1.1.1, hp.1.1.2.1, hp.2.1, hp.2.2⟩
      _ = (n.choose w * (q - 1) ^ w) * (n.choose i * (q - 1) ^ i) := by
          rw [Finset.sum_const, smul_eq_mul, pow_add]; simp [PairsWI, hn]; ring
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hch_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hdenom_pos : (0 : ℝ) < ((n.choose w : ℝ) * ((q : ℝ) - 1) ^ w) := by positivity
  have hpow_pos : (0 : ℝ) < ((q : ℝ) - 1) ^ (n - k) := by positivity
  have hreal_bound :
      ((q : ℝ) - 1) ^ (n - k) * (falseDecodeCount C' w t : ℝ) ≤
        ((n.choose w : ℝ) * ((q : ℝ) - 1) ^ w) *
          ∑ i ∈ Finset.Icc (n - k + 1 - w) t, ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i) := by
    have hcast : (((q - 1) ^ (n - k) * falseDecodeCount C' w t : ℕ) : ℝ) ≤
        (((n.choose w * (q - 1) ^ w) *
          ∑ i ∈ Finset.Icc (n - k + 1 - w) t, n.choose i * (q - 1) ^ i : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_bound
    push_cast [show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]] at hcast
    exact hcast
  rw [avgNonCasualCodewords_def, hn, hq, div_le_iff₀ hdenom_pos, one_div, inv_mul_eq_div,
    mul_comm (_ / _), ← mul_div_assoc, le_div_iff₀ hpow_pos]
  linarith

/-- Binomial tail upper bound on the McEliece–Swanson sum: with $\theta = 1 - 1 / q$ and
`t ≤ n`,
$$\frac{1}{(q - 1)^{n - k}} \sum_{i = n - k + 1 - w}^{t} \binom{n}{i}(q - 1)^i
  \le \frac{(1 - \theta)^{-k}}{\theta^{n - k}} F(t; n, \theta).$$ -/
theorem mceliece_sum_le_binomLeTailProb {q n k w t : ℕ} (hq2 : 2 ≤ q) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (ht : t ≤ n) :
    let θ : ℝ := 1 - 1 / (q : ℝ)
    (1 / ((q : ℝ) - 1) ^ (n - k)) *
        ∑ i ∈ Finset.Icc (n - k + 1 - w) t, ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i) ≤
      ((1 - θ) ^ (-(k : ℤ)) / θ ^ (n - k)) *
        TauCeti.binomLeTailProb n (1 - 1 / (q : ℝ)) ((t : ℝ) / n) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hkn)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hfloor : ⌊((t : ℝ) / (n : ℝ)) * (n : ℝ)⌋₊ = t := by
    rw [div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
  rw [TauCeti.binomLeTailProb_eq_hammingBallVolume_div (by omega : 1 ≤ q)
    (by positivity) ((div_le_one hn_pos).mpr (Nat.cast_le.mpr ht)), hfloor]
  have hpref :
      ((1 - (1 - 1 / (q : ℝ))) ^ (-(k : ℤ)) / (1 - 1 / (q : ℝ)) ^ (n - k)) =
        (q : ℝ) ^ n / ((q : ℝ) - 1) ^ (n - k) := by
    have hθ : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq_pos.ne']
    rw [show 1 - (1 - 1 / (q : ℝ)) = (q : ℝ)⁻¹ by ring, zpow_neg, zpow_natCast, inv_pow,
      inv_inv, hθ, div_pow, div_div_eq_mul_div, ← pow_add, Nat.add_sub_of_le hkn]
  rw [hpref, mul_comm ((q : ℝ) ^ n / _), div_mul_div_cancel₀ (pow_ne_zero n hq_pos.ne'),
    one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hq1_pos.le _)
  rw [TauCeti.hammingBallVolume_def]
  have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  push_cast [hq_sub]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ by positivity
  rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega

/-- Combined McEliece–Swanson and binomial-tail bound:
$$\bar{\ell}_{\mathcal{C}'}(w, t) \le
  \frac{(1 - \theta)^{-k}}{\theta^{n - k}} F(t; n, \theta).$$ -/
theorem avgNonCasualCodewords_le_binomLeTailProb
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (C' : Submodule F (ι → F)) {n q k w t : ℕ}
    (hn : Fintype.card ι = n) (hq : Fintype.card F = q)
    (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hd : n - k + 1 ≤ (C' : Set (ι → F)).hammingMinDist)
    (hw : w ≤ n) (ht : t ≤ n) :
    let θ : ℝ := 1 - 1 / (q : ℝ)
    avgNonCasualCodewords C' w t ≤
      ((1 - θ) ^ (-(k : ℤ)) / θ ^ (n - k)) *
        TauCeti.binomLeTailProb n (1 - 1 / (q : ℝ)) ((t : ℝ) / n) :=
  (avgNonCasualCodewords_le_of_le_hammingMinDist C' hn hq hq2 hd hw t).trans
    (mceliece_sum_le_binomLeTailProb hq2 hk1 hkn ht)

/-- **Chernoff bound**: for `n = q - 1` (`2 ≤ q`), `1 ≤ k ≤ n`, `θ = 1 - 1 / q`, and `t ≤ n - 1`,
$$\frac{(1 - \theta)^{-k}}{\theta^{n - k}} F(t; n, \theta) \le
  \frac{n^{k + t}}{t^t (n - t)^{n - t}}.$$ -/
theorem binomLeTailProb_mul_le_chernoff {q n k t : ℕ} (hq2 : 2 ≤ q) (hnq : n = q - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ht : t ≤ n - 1) :
    let θ : ℝ := 1 - 1 / (q : ℝ)
    ((1 - θ) ^ (-(k : ℤ)) / θ ^ (n - k)) *
        TauCeti.binomLeTailProb n (1 - 1 / (q : ℝ)) ((t : ℝ) / n) ≤
      ((n : ℝ) ^ (k + t)) / ((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t)) := by
  dsimp only
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hq_eq : (q : ℝ) = (n : ℝ) + 1 := by exact_mod_cast (by omega : q = n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_sub : (q : ℝ) - 1 = (n : ℝ) := by linarith
  have hθ_eq : 1 - 1 / (q : ℝ) = (n : ℝ) / (q : ℝ) := by rw [← hq_sub]; field_simp [hq_pos.ne']
  have hpref :
      ((1 - (1 - 1 / (q : ℝ))) ^ (-(k : ℤ)) / (1 - 1 / (q : ℝ)) ^ (n - k)) =
        (q : ℝ) ^ n / (n : ℝ) ^ (n - k) := by
    rw [show 1 - (1 - 1 / (q : ℝ)) = (q : ℝ)⁻¹ by ring, zpow_neg, zpow_natCast, inv_pow,
      inv_inv, hθ_eq, div_pow, div_div_eq_mul_div, ← pow_add, Nat.add_sub_of_le hkn]
  have hδ1 : (t : ℝ) / (n : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [hθ_eq, div_le_div_iff₀ hn_pos hq_pos, hq_eq]
    have ht1 : (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ n)
    nlinarith
  have htail := TauCeti.binomLeTailProb_le_rpow_qaryEntropyBase hq2 hn1 (by positivity) hδ1
  have hpref_nn : 0 ≤ (1 - (1 - 1 / (q : ℝ))) ^ (-(k : ℤ)) / (1 - 1 / (q : ℝ)) ^ (n - k) := by
    rw [hpref]; positivity
  refine (mul_le_mul_of_nonneg_left htail hpref_nn).trans_eq ?_
  rw [hpref,
    show -(n : ℝ) * (1 - Real.qaryEntropyBase q ((t : ℝ) / n)) =
      (n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n) - (n : ℝ) by ring,
    Real.rpow_sub hq_pos, Real.rpow_natCast, mul_comm ((q : ℝ) ^ n / _),
    div_mul_div_cancel₀ (pow_ne_zero n hq_pos.ne')]
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Nat.cast_zero, zero_div, Real.qaryEntropyBase_zero, mul_zero, Real.rpow_zero,
      add_zero, pow_zero, Nat.sub_zero, one_mul]
    rw [show (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn],
      div_mul_eq_div_div, div_self (pow_ne_zero k hn_pos.ne')]
  · have htn : t < n := by omega
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
    have hrpow_eq :
        (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n)) =
          (n : ℝ) ^ (n + t) / ((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t)) := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      have h1mt : 1 - (t : ℝ) / (n : ℝ) = ((n - t : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub htn.le]; field_simp [hn_pos.ne']
      rw [Real.log_rpow hq_pos, Real.qaryEntropyBase_eq_logb, Real.logb, Real.logb, Real.logb,
        hq_sub, h1mt, Real.log_div ht_real.ne' hn_pos.ne', Real.log_div hnt_pos.ne' hn_pos.ne',
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_sub htn.le]
      field_simp [hlogq, hn_pos.ne']; ring
    rw [hrpow_eq, div_div,
      mul_comm (((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t))) ((n : ℝ) ^ (n - k)), ← div_div]
    congr 1
    rw [show (n : ℝ) ^ (n + t) = (n : ℝ) ^ (k + t) * (n : ℝ) ^ (n - k) by
        rw [← pow_add]; congr 1; omega,
      mul_div_cancel_right₀ _ (pow_ne_zero (n - k) hn_pos.ne')]

/-- **Jensen entropy bound**: for `1 ≤ n` and `t ≤ n`,
$$\frac{n^{k + t}}{t^t (n - t)^{n - t}} \le 2^n n^{k + t - n},$$
and when `k + t ≤ n`, the right-hand side equals $2^n / n^{n - k - t}$. -/
theorem chernoff_le_jensen {n k t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    ((n : ℝ) ^ (k + t)) / ((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t)) ≤
      (2 : ℝ) ^ n * (n : ℝ) ^ ((k + t : ℤ) - (n : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpow_split :
      ((n : ℝ) ^ (k + t)) = (n : ℝ) ^ n * (n : ℝ) ^ ((k + t : ℤ) - (n : ℤ)) := by
    rw [← Real.rpow_natCast (n : ℝ) (k + t), ← Real.rpow_natCast (n : ℝ) n,
      ← Real.rpow_intCast (n : ℝ) ((k + t : ℤ) - (n : ℤ)), ← Real.rpow_add hn_pos]
    congr 1; push_cast; ring
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Nat.add_zero] at hpow_split
    simp only [add_zero, pow_zero, Nat.sub_zero, one_mul, Nat.cast_zero]
    rw [hpow_split, mul_div_cancel_left₀ _ (pow_ne_zero n hn_pos.ne')]
    exact le_mul_of_one_le_left (zpow_nonneg hn_pos.le _) h2pow_ge
  · rcases eq_or_lt_of_le ht with rfl | htn
    · simp only [Nat.sub_self, pow_zero, mul_one]
      rw [hpow_split, mul_div_cancel_left₀ _ (pow_ne_zero t hn_pos.ne')]
      exact le_mul_of_one_le_left (zpow_nonneg hn_pos.le _) h2pow_ge
    · have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbin_le : Real.binEntropy ((t : ℝ) / (n : ℝ)) ≤ Real.log 2 := by
        have hq2 := Real.qaryEntropyReal_le_one (s := 2) (by norm_num) (by positivity)
          ((div_le_one hn_pos).mpr (Nat.cast_le.mpr ht))
        rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
          zero_add, div_le_one (Real.log_pos (by norm_num))] at hq2
        exact hq2
      have h1mx : 1 - (t : ℝ) / (n : ℝ) = ((n - t : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub htn.le]; field_simp [hn_pos.ne']
      have hmul_log :
          Real.log ((n : ℝ) ^ n / ((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t))) ≤
            (n : ℝ) * Real.log 2 := by
        have hstep := mul_le_mul_of_nonneg_left hbin_le hn_pos.le
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1mx] at hstep
        simp only [Real.negMulLog_def] at hstep
        rw [Real.log_div ht_real.ne' hn_pos.ne', Real.log_div hnt_pos.ne' hn_pos.ne',
          Nat.cast_sub htn.le] at hstep
        rw [Real.log_div (pow_ne_zero n hn_pos.ne') (by positivity),
          Real.log_mul (pow_ne_zero t ht_real.ne') (pow_ne_zero (n - t) hnt_pos.ne'),
          Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub htn.le]
        have halg :
            (n : ℝ) * (-((t : ℝ) / (n : ℝ) * (Real.log (t : ℝ) - Real.log (n : ℝ))) +
              -(((n : ℝ) - (t : ℝ)) / (n : ℝ) *
                (Real.log ((n : ℝ) - (t : ℝ)) - Real.log (n : ℝ)))) =
              (n : ℝ) * Real.log (n : ℝ) -
                ((t : ℝ) * Real.log (t : ℝ) +
                  ((n : ℝ) - (t : ℝ)) * Real.log ((n : ℝ) - (t : ℝ))) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have hexp_le :
          (n : ℝ) ^ n / ((t : ℝ) ^ t * ((n - t : ℕ) : ℝ) ^ (n - t)) ≤ (2 : ℝ) ^ n := by
        have h1 := Real.exp_le_exp.mpr hmul_log
        rwa [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h1
      rw [hpow_split, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hexp_le (zpow_nonneg hn_pos.le _)

/-- Simplification of the Jensen bound right-hand side `(2 : ℝ) ^ n * (n : ℝ) ^ ((k + t : ℤ) - n)`
when `k + t ≤ n`. -/
theorem two_pow_mul_zpow_eq_div {n k t : ℕ} (hkt : k + t ≤ n) :
    (2 : ℝ) ^ n * (n : ℝ) ^ ((k + t : ℤ) - (n : ℤ)) =
      (2 : ℝ) ^ n / (n : ℝ) ^ (n - k - t) := by
  rw [show ((k + t : ℤ) - (n : ℤ)) = -((n - k - t : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Combined chain from `\eqref{eq:mceliece1}` through `\eqref{eq:jensen}` at the asymptotic
Guruswami–Sudan decoding radius $t_\infty = (n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor)_+$: for any
linear code `C' ≤ ι → F` of length `n = q - 1` (`2 ≤ q`), `1 ≤ k ≤ n`, and minimum distance at
least `n - k + 1`,
$$\bar{\ell}_{\mathcal{C}'}(w, t_\infty) \le
  \frac{2^n}{n^{\lfloor \sqrt{(k - 1) n} \rfloor - (k - 1)}}.$$ -/
theorem avgNonCasualCodewords_gsAsymptoticRadius_le_two_pow_div
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (C' : Submodule F (ι → F)) {n q k w : ℕ}
    (hn : Fintype.card ι = n) (hq : Fintype.card F = q)
    (hq2 : 2 ≤ q) (hnq : n = q - 1) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hd : n - k + 1 ≤ (C' : Set (ι → F)).hammingMinDist) (hw : w ≤ n) :
    avgNonCasualCodewords C' w (TauCeti.gsAsymptoticRadius n k).toNat ≤
      (2 : ℝ) ^ n /
        (n : ℝ) ^ (Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) - (k - 1)) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have ht_pred := gsAsymptoticRadius_toNat_le_pred (k := k) hn1
  have ht_le : (TauCeti.gsAsymptoticRadius n k).toNat ≤ n := ht_pred.trans (Nat.sub_le n 1)
  obtain ⟨hkt, hslack⟩ := add_gsAsymptoticRadius_toNat_le_and_sub_eq hk1 hkn
  calc avgNonCasualCodewords C' w (TauCeti.gsAsymptoticRadius n k).toNat
      ≤ ((1 - (1 - 1 / (q : ℝ))) ^ (-(k : ℤ)) / (1 - 1 / (q : ℝ)) ^ (n - k)) *
          TauCeti.binomLeTailProb n (1 - 1 / (q : ℝ))
            (((TauCeti.gsAsymptoticRadius n k).toNat : ℝ) / n) :=
        avgNonCasualCodewords_le_binomLeTailProb C' hn hq hq2 hk1 hkn hd hw ht_le
    _ ≤ ((n : ℝ) ^ (k + (TauCeti.gsAsymptoticRadius n k).toNat)) /
          (((TauCeti.gsAsymptoticRadius n k).toNat : ℝ) ^ (TauCeti.gsAsymptoticRadius n k).toNat *
            ((n - (TauCeti.gsAsymptoticRadius n k).toNat : ℕ) : ℝ) ^
              (n - (TauCeti.gsAsymptoticRadius n k).toNat)) :=
        binomLeTailProb_mul_le_chernoff hq2 hnq hk1 hkn ht_pred
    _ ≤ (2 : ℝ) ^ n * (n : ℝ) ^ ((k + (TauCeti.gsAsymptoticRadius n k).toNat : ℤ) - (n : ℤ)) :=
        chernoff_le_jensen hn1 ht_le
    _ = (2 : ℝ) ^ n / (n : ℝ) ^ (Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) - (k - 1)) := by
        rw [two_pow_mul_zpow_eq_div hkt, hslack]

/-- Sharpened upper bound when the random-coding heuristic
$\bar{\ell}_{\mathcal{C}}(w, t_\infty) \le
  q^{-(1 + \lfloor k / p \rfloor)} \bar{\ell}_{\mathcal{C}'}(w, t_\infty)$
is assumed explicitly (`q = n + 1`). -/
theorem cpQuotGRSCode_avgNonCasualCodewords_le_of_heuristic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n q p k w : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) (hnq : n = q - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (α : Fin n → Fˣ) (hα : Function.Injective α) (hw : w ≤ n)
    (hheur :
      avgNonCasualCodewords (cpQuotGRSCode F p k α) w
          (TauCeti.gsAsymptoticRadius n k).toNat ≤
        (q : ℝ) ^ (-1 - (k / p : ℕ) : ℤ) *
          avgNonCasualCodewords (TauCeti.grsCode (fun i ↦ (α i : F)) α k) w
            (TauCeti.gsAsymptoticRadius n k).toNat) :
    avgNonCasualCodewords (cpQuotGRSCode F p k α) w (TauCeti.gsAsymptoticRadius n k).toNat ≤
      (2 : ℝ) ^ n /
        ((n : ℝ) ^ (Nat.floor (Real.sqrt (((k - 1) * n : ℕ) : ℝ)) - (k - 1)) *
          ((n : ℝ) + 1) ^ (1 + k / p)) := by
  have hα' : Function.Injective (fun i : Fin n ↦ (α i : F)) := fun _ _ h ↦ hα (Units.ext h)
  have hd : n - k + 1 ≤
      (TauCeti.grsCode (fun i ↦ (α i : F)) α k : Set (Fin n → F)).hammingMinDist := by
    rw [TauCeti.hammingMinDist_grsCode hα' α hk1 (by simpa using hkn), Fintype.card_fin]
  have hgrs := avgNonCasualCodewords_gsAsymptoticRadius_le_two_pow_div
    (TauCeti.grsCode (fun i ↦ (α i : F)) α k) (Fintype.card_fin n) hq hq2 hnq hk1 hkn hd hw
  have hq_eq : (q : ℝ) = (n : ℝ) + 1 := by exact_mod_cast (by omega : q = n + 1)
  have hq_zpow : (q : ℝ) ^ (-1 - (k / p : ℕ) : ℤ) = (((n : ℝ) + 1) ^ (1 + k / p))⁻¹ := by
    rw [show (-1 - (k / p : ℕ) : ℤ) = -((1 + k / p : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, hq_eq]
  refine hheur.trans ((mul_le_mul_of_nonneg_left hgrs (zpow_nonneg (by positivity) _)).trans_eq ?_)
  rw [hq_zpow, inv_mul_eq_div, div_div]

end McElieceAndChernoff

/-! ### 4. Asymptotic Decay as $n \to \infty$ -/

section Asymptotics

private lemma sqrt_sub_pos_of_mem_Ioo {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt R - R := by
  have hlt : R < Real.sqrt R := by
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.1.le).symm
      _ < Real.sqrt R := Real.sqrt_lt_sqrt (sq_nonneg R) (by nlinarith [hR.1, hR.2])
  linarith

private lemma tendsto_mul_atBot_of_ge_one {N : ℕ → ℕ} {f : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hf : Tendsto f atTop atBot) :
    Tendsto (fun m ↦ (N m : ℝ) * f m) atTop atBot := by
  refine tendsto_atBot_mono' atTop ?_ hf
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hf.eventually (eventually_le_atBot (-1))] with m hm1 hm_neg
  have hm_ge1 : (1 : ℝ) ≤ (N m : ℝ) := by exact_mod_cast hm1
  nlinarith

private lemma tendsto_log_add_one_div_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right atTop 1 hnat)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    refine (by simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  refine (by simpa using h1.mul h2 :
    Tendsto (fun n : ℕ ↦
      (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)))
      atTop (nhds 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_mul_div_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)

/-- Paper line-1085 asymptotic formula: for any fixed rate $R \in (0, 1)$,
$$n \Bigl(\log 2 - (\sqrt{R} - R)\log n - \frac{1 + R}{n}\log(n + 1)\Bigr) \to -\infty$$
as $n \to \infty$. -/
theorem tendsto_line1085_formula_atBot {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * (Real.log 2 - (Real.sqrt R - R) * Real.log n -
          ((1 + R) / n) * Real.log (n + 1)))
      atTop atBot := by
  have hmul_log := Tendsto.const_mul_atTop (sqrt_sub_pos_of_mem_Ioo hR)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrem :
      Tendsto (fun n : ℕ ↦ ((1 + R) / (n : ℝ)) * Real.log ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using
      tendsto_log_add_one_div_nhds_zero.const_mul (1 + R)
  have hhead : Tendsto (fun n : ℕ ↦ Real.log 2 - ((1 + R) / (n : ℝ)) * Real.log ((n : ℝ) + 1))
      atTop (nhds (Real.log 2)) := by simpa using tendsto_const_nhds.sub hrem
  refine tendsto_mul_atBot_of_ge_one tendsto_id (tendsto_atBot_mono' atTop ?_
    (tendsto_atBot_add_const_left atTop (Real.log 2 + 1) (tendsto_neg_atTop_atBot.comp hmul_log)))
  filter_upwards
    [hhead.eventually (ge_mem_nhds (by linarith : Real.log 2 < Real.log 2 + 1))] with n hn
  dsimp only [Function.comp] at *; linarith

/-- For any fixed rate $R \in (0, 1)$, length sequence $N_m \to \infty$, and dimension sequence
$k_m \ge 1$ with $k_m / N_m \to R$, the floor-square-root exponent
$N_m \log 2 - (\lfloor \sqrt{(k_m - 1) N_m} \rfloor - (k_m - 1)) \log N_m$ tends to $-\infty$. -/
theorem tendsto_asymptotic_exponent_atBot_seq {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hk1 : ∀ m, 1 ≤ N m → 1 ≤ k m)
    (hkR : Tendsto (fun m ↦ (k m : ℝ) / N m) atTop (nhds R)) :
    Tendsto (fun m : ℕ ↦
        (N m : ℝ) * Real.log 2 -
          ((Nat.floor (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ)) : ℝ) -
            ((k m - 1 : ℕ) : ℝ)) * Real.log (N m))
      atTop atBot := by
  have hc_pos := sqrt_sub_pos_of_mem_Ioo hR
  have hN1 : ∀ᶠ m in atTop, 1 ≤ N m := hN.eventually (eventually_ge_atTop 1)
  have hnat : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hinv : Tendsto (fun m ↦ (1 : ℝ) / (N m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hk_sub : Tendsto (fun m ↦ ((k m - 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (nhds R) := by
    refine (by simpa using hkR.sub hinv :
      Tendsto (fun m ↦ (k m : ℝ) / (N m : ℝ) - 1 / (N m : ℝ)) atTop (nhds R)).congr' ?_
    filter_upwards [hN1] with m hm; rw [Nat.cast_sub (hk1 m hm), Nat.cast_one, sub_div]
  have hsqrt_div :
      Tendsto (fun m ↦ Real.sqrt (((k m - 1) * N m : ℕ) : ℝ) / (N m : ℝ))
        atTop (nhds (Real.sqrt R)) := by
    refine ((Real.continuous_sqrt.tendsto R).comp hk_sub).congr' ?_
    filter_upwards [hN1] with m hm; dsimp only [Function.comp]
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hm
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
      div_eq_div_iff (Real.sqrt_pos.mpr hNm_pos).ne' hNm_pos.ne', mul_assoc,
      Real.mul_self_sqrt hNm_pos.le]
  have hfloor_div :
      Tendsto (fun m ↦ (Nat.floor (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ)) : ℝ) / (N m : ℝ))
        atTop (nhds (Real.sqrt R)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsqrt_div.sub hinv) hsqrt_div ?_ ?_
    · filter_upwards [hN1] with m hm
      have hlt := Nat.lt_floor_add_one (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ))
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at hlt
      rw [inv_eq_one_div, div_sub_div_same, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm),
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      linarith
    · filter_upwards [hN1] with m _
      exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  let δ : ℕ → ℝ := fun m ↦
    ((Nat.floor (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ)) : ℝ) - ((k m - 1 : ℕ) : ℝ)) / (N m : ℝ)
  have hδ : Tendsto δ atTop (nhds (Real.sqrt R - R)) :=
    (hfloor_div.sub hk_sub).congr fun m ↦ by dsimp [δ]; ring
  have hlog : Tendsto (fun m ↦ Real.log (N m : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hinner : Tendsto (fun m ↦ Real.log 2 - δ m * Real.log (N m : ℝ)) atTop atBot := by
    have hc2_pos : 0 < (Real.sqrt R - R) / 2 := by linarith
    refine tendsto_atBot_mono' atTop ?_ (tendsto_atBot_add_const_left atTop (Real.log 2)
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc2_pos hlog)))
    filter_upwards
      [hδ.eventually (le_mem_nhds (by linarith : (Real.sqrt R - R) / 2 < Real.sqrt R - R)),
       hlog.eventually (eventually_ge_atTop 0)] with m hδ_ge hlog0
    dsimp only [Function.comp] at *; linarith [mul_le_mul_of_nonneg_right hδ_ge hlog0]
  refine (tendsto_mul_atBot_of_ge_one hN hinner).congr' ?_
  filter_upwards [hN1] with m hm
  have hNm_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hm
  dsimp [δ]; field_simp [hNm_pos.ne']

/-- For any fixed rate $R \in (0, 1)$ and any sequence $k : \mathbb{N} \to \mathbb{N}$ with
$1 \le k_n$ (for $n \ge 1$) and $k_n / n \to R$, the exact floor-square-root exponent
$n \log 2 - (\lfloor \sqrt{(k_n - 1) n} \rfloor - (k_n - 1)) \log n$ tends to $-\infty$ as
$n \to \infty$. -/
theorem tendsto_asymptotic_exponent_atBot {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ → ℕ} (hk1 : ∀ n, 1 ≤ n → 1 ≤ k n)
    (hkR : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (nhds R)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * Real.log 2 -
          ((Nat.floor (Real.sqrt (((k n - 1) * n : ℕ) : ℝ)) : ℝ) -
            ((k n - 1 : ℕ) : ℝ)) * Real.log n)
      atTop atBot :=
  tendsto_asymptotic_exponent_atBot_seq hR tendsto_id hk1 hkR

/-- Exponential decay to `0` of $2^{N_m} / N_m^{\lfloor \sqrt{(k_m - 1) N_m} \rfloor - (k_m - 1)}$
along any sequence $N_m \to \infty$. -/
theorem tendsto_two_pow_div_rpow_asymptotic_zero_seq {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hk1 : ∀ m, 1 ≤ N m → 1 ≤ k m) (hkn : ∀ m, 1 ≤ N m → k m ≤ N m)
    (hkR : Tendsto (fun m ↦ (k m : ℝ) / N m) atTop (nhds R)) :
    Tendsto (fun m : ℕ ↦
        (2 : ℝ) ^ N m /
          (N m : ℝ) ^ (Nat.floor (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ)) - (k m - 1)))
      atTop (nhds 0) := by
  refine (Real.tendsto_exp_atBot.comp
    (tendsto_asymptotic_exponent_atBot_seq hR hN hk1 hkR)).congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with m hm
  dsimp only [Function.comp]
  have hfl_ge : k m - 1 ≤ Nat.floor (Real.sqrt (((k m - 1) * N m : ℕ) : ℝ)) := by
    refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (Real.le_sqrt_of_sq_le ?_)
    have hmul : (k m - 1) ^ 2 ≤ (k m - 1) * N m := by
      rw [sq]; exact Nat.mul_le_mul_left _ (by have := hkn m hm; omega)
    exact_mod_cast hmul
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num), mul_comm _ (Real.log _),
    Real.exp_mul, Real.exp_log (Nat.cast_pos.mpr hm), ← Nat.cast_sub hfl_ge, Real.rpow_natCast]

/-- Exponential decay to `0` of the Jensen upper bound
$2^n / n^{\lfloor \sqrt{(k_n - 1) n} \rfloor - (k_n - 1)}$ for any fixed rate $R \in (0, 1)$. -/
theorem tendsto_two_pow_div_rpow_asymptotic_zero {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ → ℕ} (hk1 : ∀ n, 1 ≤ n → 1 ≤ k n) (hkn : ∀ n, 1 ≤ n → k n ≤ n)
    (hkR : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (nhds R)) :
    Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ n /
          (n : ℝ) ^ (Nat.floor (Real.sqrt (((k n - 1) * n : ℕ) : ℝ)) - (k n - 1)))
      atTop (nhds 0) :=
  tendsto_two_pow_div_rpow_asymptotic_zero_seq hR tendsto_id hk1 hkn hkR

/-- Asymptotic vanishing of the average number of non-casual codewords
$\bar{\ell}_{\mathcal{C}_m}(w_m, t_\infty)$ (and hence of $P_{\mathcal{C}_m}(w_m, t_\infty)$)
along any sequence of CP-associated GRS subcodes of lengths $N_m \to \infty$ over fields of
size $N_m + 1$ at fixed rate $R \in (0, 1)$. -/
theorem tendsto_cpQuotGRSCode_avgNonCasualCodewords_zero {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (F : ℕ → Type*) [∀ m, Field (F m)] [∀ m, Fintype (F m)] [∀ m, DecidableEq (F m)]
    (hcard : ∀ m, Fintype.card (F m) = N m + 1)
    (p : ℕ → ℕ) (α : ∀ m, Fin (N m) → (F m)ˣ) (hα : ∀ m, Function.Injective (α m))
    {k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ N m → 1 ≤ k m) (hkn : ∀ m, 1 ≤ N m → k m ≤ N m)
    (hkR : Tendsto (fun m ↦ (k m : ℝ) / N m) atTop (nhds R))
    {w : ℕ → ℕ} (hw : ∀ m, w m ≤ N m) :
    Tendsto (fun m ↦
        avgNonCasualCodewords (cpQuotGRSCode (F m) (p m) (k m) (α m)) (w m)
          (TauCeti.gsAsymptoticRadius (N m) (k m)).toNat)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_two_pow_div_rpow_asymptotic_zero_seq hR hN hk1 hkn hkR)
    (Eventually.of_forall fun m ↦ avgNonCasualCodewords_nonneg _ _ _) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with m hm
  have hα' : Function.Injective (fun i : Fin (N m) ↦ (α m i : F m)) :=
    fun _ _ h ↦ hα m (Units.ext h)
  have hd : N m - k m + 1 ≤
      (TauCeti.grsCode (fun i ↦ (α m i : F m)) (α m) (k m) :
        Set (Fin (N m) → F m)).hammingMinDist := by
    rw [TauCeti.hammingMinDist_grsCode hα' (α m) (hk1 m hm) (by simpa using hkn m hm),
      Fintype.card_fin]
  have hsub := (cpQuotGRSCode_falseDecodeProb_le_grsCode_avgNonCasualCodewords
    (F m) (p m) (k m) ((k m - 1) * N m + 1) (w m) (α m)).2
  rw [TauCeti.gsDecodingRadius_eq_gsAsymptoticRadius_of_gt (by omega)] at hsub
  exact hsub.trans (avgNonCasualCodewords_gsAsymptoticRadius_le_two_pow_div
    (TauCeti.grsCode (fun i ↦ (α m i : F m)) (α m) (k m))
    (Fintype.card_fin _) (hcard m) (by omega) (by omega) (hk1 m hm) (hkn m hm) hd (hw m))

/-- Non-vacuity witness for `tendsto_cpQuotGRSCode_avgNonCasualCodewords_zero`: for any rate
$R \in (0, 1)$, taking `k n = max 1 ⌊R * n⌋₊` satisfies `1 ≤ k n`, `k n ≤ n` (for `n ≥ 1`), and
`(k n : ℝ) / n → R`. -/
theorem tendsto_max_one_floor_mul_div {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    let k : ℕ → ℕ := fun n ↦ max 1 ⌊R * (n : ℝ)⌋₊
    (∀ n, 1 ≤ n → 1 ≤ k n) ∧ (∀ n, 1 ≤ n → k n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds R) := by
  dsimp only
  refine ⟨fun _ _ ↦ le_max_left 1 _, fun n hn ↦ max_le hn ?_, ?_⟩
  · exact Nat.floor_le_of_le (by nlinarith [hR.1, hR.2, (show (1 : ℝ) ≤ n by exact_mod_cast hn)])
  · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hfl1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊R * (n : ℝ)⌋₊ := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (1 / R) + 1)] with n hn
      have hceil : 1 / R ≤ (n : ℝ) :=
        (Nat.ceil_le.mp (by omega : Nat.ceil (1 / R) ≤ n)).trans (by norm_num)
      have h1R : 1 ≤ R * (n : ℝ) := by linarith [(div_le_iff₀ hR.1).mp hceil]
      exact (Nat.le_floor_iff (mul_nonneg hR.1.le (Nat.cast_nonneg n))).mpr (by exact_mod_cast h1R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hfl1] with n hn h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [max_eq_right h1, le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne']
      linarith [Nat.lt_floor_add_one (R * (n : ℝ))]
    · filter_upwards [eventually_ge_atTop 1, hfl1] with n hn h1
      rw [max_eq_right h1, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact Nat.floor_le (mul_nonneg hR.1.le (Nat.cast_nonneg n))

end Asymptotics

/-! ### 5. Erratum Counterexamples for Heuristic Bound `\eqref{eq:bound2}` -/

section Bound2Errata

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Explicit unit evaluation equivalence `Fin 2 ≃ (ZMod 3)ˣ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def αZMod3 : Fin 2 ≃ (ZMod 3)ˣ where
  toFun := ![1, -1]
  invFun u := if (u : ZMod 3) = 1 then 0 else 1
  left_inv := by decide
  right_inv := by decide

private lemma count_and_prob_of_const_code {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → Fˣ) (C : Submodule F (Fin n → F))
    (hC : ∀ c : Fin n → F, c ∈ C ↔ ∃ a : F, c = fun i ↦ (α i : F) * a) :
    falseDecodeCount C (n - 1) 1 = n * (Fintype.card F - 1) ∧
      (by classical
        exact (Finset.univ.filter fun u : Fin n → F ↦
          hammingNorm u = n - 1 ∧ (falseDecodeSet C u 1).Nonempty).card) =
        n * (Fintype.card F - 1) := by
  classical
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, hn⟩
  have hj01 : j₀ ≠ j₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp [j₀, j₁] at hval; omega
  have hex_ne : ∀ i : Fin n, ∃ j : Fin n, j ≠ i := fun i ↦
    if h : i = j₀ then ⟨j₁, h ▸ hj01.symm⟩ else ⟨j₀, Ne.symm h⟩
  let imgFn : Fin n × Fˣ → (Fin n → F) := fun p i ↦ if i = p.1 then 0 else (α i : F) * (p.2 : F)
  have himg_inj : Function.Injective imgFn := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have h0 : (0 : F) = (α i₁ : F) * (a₂ : F) := by simpa [imgFn, hne] using congrFun heq i₁
      exact mul_ne_zero (α i₁).ne_zero a₂.ne_zero h0.symm
    subst hi
    obtain ⟨j, hj⟩ := hex_ne i₁
    have hval : (α j : F) * (a₁ : F) = (α j : F) * (a₂ : F) := by
      simpa [imgFn, hj] using congrFun heq j
    exact Prod.ext rfl (Units.ext (mul_left_cancel₀ (α j).ne_zero hval))
  have agree_ne : ∀ {u : Fin n → F} {a : F} {i₀ i : Fin n},
      a ≠ 0 → u i₀ = 0 → i ≠ i₀ → hammingDist (fun i ↦ (α i : F) * a) u ≤ 1 →
      (α i : F) * a = u i := by
    intro u a i₀ i ha hi₀ hne hdist; by_contra hdiff
    have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ.filter fun k ↦ (α k : F) * a ≠ u k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with hk_eq | hk'
      · rw [hk_eq]; exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hi₀]; exact mul_ne_zero (α i₀).ne_zero ha⟩
      · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
    have h2 : 2 ≤ hammingDist (fun i ↦ (α i : F) * a) u := by
      have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne.symm] at hc
    linarith
  have hex_zero : ∀ u : Fin n → F, hammingNorm u = n - 1 → ∃ i₀ : Fin n, u i₀ = 0 := by
    intro u hu
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i ↦ u i = 0)
    have hcompl : (Finset.univ.filter fun i : Fin n ↦ ¬ u i = 0) =
        Finset.univ.filter fun i ↦ u i ≠ 0 := by ext i; simp
    have hu' : (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card = n - 1 := by
      simpa [hammingNorm] using hu
    rw [hcompl, hu', Finset.card_univ, Fintype.card_fin] at hpart
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp
      (by omega : (Finset.univ.filter fun i : Fin n ↦ u i = 0).card = 1)
    have hmem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ u i = 0 := by
      rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    exact ⟨i₀, (Finset.mem_filter.mp hmem).2⟩
  have hcard_le1 : ∀ u : Fin n → F, hammingNorm u = n - 1 → (falseDecodeSet C u 1).card ≤ 1 := by
    intro u hu
    obtain ⟨i₀, hi₀⟩ := hex_zero u hu
    obtain ⟨j, hj⟩ := hex_ne i₀
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
    rw [mem_falseDecodeSet] at hc₁ hc₂
    obtain ⟨a₁, rfl⟩ := (hC c₁).mp hc₁.1; obtain ⟨a₂, rfl⟩ := (hC c₂).mp hc₂.1
    rw [mul_left_cancel₀ (α j).ne_zero
      ((agree_ne (fun h0 ↦ hc₁.2.1 (by ext i; simp [h0])) hi₀ hj hc₁.2.2).trans
       (agree_ne (fun h0 ↦ hc₂.2.1 (by ext i; simp [h0])) hi₀ hj hc₂.2.2).symm)]
  have hfilt_eq :
      (Finset.univ.filter fun u : Fin n → F ↦
        hammingNorm u = n - 1 ∧ (falseDecodeSet C u 1).Nonempty) =
      Finset.univ.image imgFn := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hu, c, hc⟩ ↦ ?_, ?_⟩
    · rw [mem_falseDecodeSet] at hc
      obtain ⟨a, rfl⟩ := (hC c).mp hc.1
      have ha : a ≠ 0 := fun h0 ↦ hc.2.1 (by ext i; simp [h0])
      obtain ⟨i₀, hi₀⟩ := hex_zero u hu
      refine ⟨(i₀, Units.mk0 a ha), ?_⟩
      ext i; dsimp [imgFn]; split_ifs with h
      · rw [h, hi₀]
      · exact agree_ne ha hi₀ h hc.2.2
    · rintro ⟨⟨i₀, au⟩, rfl⟩
      refine ⟨?_, fun i ↦ (α i : F) * (au : F), ?_⟩
      · have hsupp : (Finset.univ.filter fun i : Fin n ↦ imgFn (i₀, au) i ≠ 0) =
            Finset.univ.erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, imgFn]
          split_ifs with h <;> simp [h, (α i).ne_zero, au.ne_zero]
        rw [hammingNorm, hsupp, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
      · rw [mem_falseDecodeSet]
        refine ⟨(hC _).mpr ⟨au, rfl⟩,
          fun h0 ↦ mul_ne_zero (α i₀).ne_zero au.ne_zero (congrFun h0 i₀), ?_⟩
        have hsub : (Finset.univ.filter fun i : Fin n ↦
            (α i : F) * (au : F) ≠ imgFn (i₀, au) i) ⊆ {i₀} := by
          intro i hi; rw [Finset.mem_singleton]; by_contra hne
          exact (Finset.mem_filter.mp hi).2 (by simp [imgFn, hne])
        exact (Finset.card_le_card hsub).trans (by simp)
  have hprob_card :
      (Finset.univ.filter fun u : Fin n → F ↦
        hammingNorm u = n - 1 ∧ (falseDecodeSet C u 1).Nonempty).card =
      n * (Fintype.card F - 1) := by
    rw [hfilt_eq, Finset.card_image_of_injective _ himg_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
  refine ⟨?_, hprob_card⟩
  rw [falseDecodeCount_def, ← hprob_card,
    show (Finset.univ.filter fun u : Fin n → F ↦
        hammingNorm u = n - 1 ∧ (falseDecodeSet C u 1).Nonempty) =
      (Finset.univ.filter fun u : Fin n → F ↦ hammingNorm u = n - 1).filter
        (fun u ↦ (falseDecodeSet C u 1).Nonempty) by ext u; simp,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  split_ifs with hne
  · have hle := hcard_le1 u (Finset.mem_filter.mp hu).2
    have hge := Finset.card_pos.mpr hne; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- **Erratum counterexample (`\eqref{eq:bound2}`, `ZMod 3`)**: over $\mathbb{F}_3$ with
$q = p = 3$, $n = q - 1 = 2$, $k = 1$, $w = 1$, and $t = 1 = t_1 = t_\infty$, the CP-associated
GRS code $\mathcal{C}$ and ambient GRS code $\mathcal{C}'$ coincide and satisfy
$P_{\mathcal{C}}(1, 1) = \bar{\ell}_{\mathcal{C}}(1, 1) = \bar{\ell}_{\mathcal{C}'}(1, 1) = 1$,
whereas $q^{-1 - \lfloor k / p \rfloor} \bar{\ell}_{\mathcal{C}'}(1, 1) = 1 / 3 < 1$. -/
theorem bound2_zmod3_counterexample :
    let C := cpQuotGRSCode (ZMod 3) 3 1 αZMod3
    let C' := TauCeti.grsCode (fun i ↦ (αZMod3 i : ZMod 3)) αZMod3 1
    TauCeti.gsDecodingRadius 2 1 1 = 1 ∧ TauCeti.gsAsymptoticRadius 2 1 = 1 ∧
      falseDecodeProb C 1 1 = 1 ∧ avgNonCasualCodewords C 1 1 = 1 ∧
      avgNonCasualCodewords C' 1 1 = 1 ∧
      (Fintype.card (ZMod 3) : ℝ) ^ (-1 - (1 / 3 : ℕ) : ℤ) *
        avgNonCasualCodewords C' 1 1 < falseDecodeProb C 1 1 := by
  dsimp only
  have hCC' : cpQuotGRSCode (ZMod 3) 3 1 αZMod3 =
      TauCeti.grsCode (fun i ↦ (αZMod3 i : ZMod 3)) αZMod3 1 :=
    cpQuotGRSCode_eq_grsCode_of_lt (ZMod 3) (by decide : 1 < 3) αZMod3
  have hrad1 : TauCeti.gsDecodingRadius 2 1 1 = 1 := by
    rw [TauCeti.gsDecodingRadius_def, TauCeti.gsDecodingThreshold_def,
      show TauCeti.gsWeightBound 2 1 1 = 0 by rw [TauCeti.gsWeightBound_def]; simp]; norm_num
  have hrad_inf : TauCeti.gsAsymptoticRadius 2 1 = 1 := by rw [TauCeti.gsAsymptoticRadius_def]; simp
  have hC_mem : ∀ c : Fin 2 → ZMod 3,
      c ∈ cpQuotGRSCode (ZMod 3) 3 1 αZMod3 ↔
        ∃ a : ZMod 3, c = fun i ↦ (αZMod3 i : ZMod 3) * a := by
    intro c; rw [hCC', TauCeti.grsCode_def, LinearMap.mem_range]
    refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.1.coeff 0, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨⟨Polynomial.C a, ?_⟩, ?_⟩⟩
    · have hfeq : f.1 = Polynomial.C (f.1.coeff 0) := by
        ext m; rw [Polynomial.coeff_C]; rcases m with _ | m
        · simp
        · rw [ite_eq_right (Nat.succ_ne_zero m)]
          exact (Polynomial.degree_lt_iff_coeff_zero f.1 1).mp
            (Polynomial.mem_degreeLT.mp f.2) (m + 1) (by omega)
      ext i; have hfi := congrFun hf i
      rw [TauCeti.grsEvalLinearMap_apply, hfeq, Polynomial.eval_C] at hfi; exact hfi.symm
    · rw [Polynomial.mem_degreeLT]; exact Polynomial.degree_C_le.trans_lt (by decide)
    · ext i; simp [TauCeti.grsEvalLinearMap_apply, ha]
  obtain ⟨hcnt, hprb⟩ := count_and_prob_of_const_code (by decide : 2 ≤ 2) αZMod3
    (cpQuotGRSCode (ZMod 3) 3 1 αZMod3) hC_mem
  have hprob : falseDecodeProb (cpQuotGRSCode (ZMod 3) 3 1 αZMod3) 1 1 = 1 := by
    rw [falseDecodeProb_eq_div_natCast, hprb]; norm_num [ZMod.card]
  have havg : avgNonCasualCodewords (cpQuotGRSCode (ZMod 3) 3 1 αZMod3) 1 1 = 1 := by
    rw [avgNonCasualCodewords_eq_div_natCast, hcnt]; norm_num [ZMod.card]
  have havg' : avgNonCasualCodewords
      (TauCeti.grsCode (fun i ↦ (αZMod3 i : ZMod 3)) αZMod3 1) 1 1 = 1 := by rw [← hCC']; exact havg
  refine ⟨hrad1, hrad_inf, hprob, havg, havg', ?_⟩
  rw [hprob, havg', ZMod.card]; norm_num

/-- **Erratum counterexample (`\eqref{eq:bound2}`, `q = 4`)**: over any field $F$ of size $4$
(such as $\mathbb{F}_4 = \mathrm{GF}(2^2)$) with $p = 2, n = 3, k = 2, w = 2, t = 1 = t_\infty$
(where $\mathcal{C} \subsetneq \mathcal{C}'$), for any unit evaluation bijection
$\alpha : \mathrm{Fin}\,3 \simeq F^\times$ one has
$P_{\mathcal{C}}(2, 1) = \bar{\ell}_{\mathcal{C}}(2, 1) = 1 / 3 > 5 / 24 \ge
  4^{-1 - \lfloor 2 / 2 \rfloor} \bar{\ell}_{\mathcal{C}'}(2, 1)$. -/
theorem bound2_gf4_counterexample {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcardF : Fintype.card F = 4) (α : Fin 3 ≃ Fˣ) :
    TauCeti.gsAsymptoticRadius 3 2 = 1 ∧
      falseDecodeProb (cpQuotGRSCode F 2 2 α) 2 1 = 1 / 3 ∧
      avgNonCasualCodewords (cpQuotGRSCode F 2 2 α) 2 1 = 1 / 3 ∧
      (Fintype.card F : ℝ) ^ (-1 - (2 / 2 : ℕ) : ℤ) *
        avgNonCasualCodewords (TauCeti.grsCode (fun i ↦ (α i : F)) α 2) 2 1 ≤ 5 / 24 ∧
      (Fintype.card F : ℝ) ^ (-1 - (2 / 2 : ℕ) : ℤ) *
        avgNonCasualCodewords (TauCeti.grsCode (fun i ↦ (α i : F)) α 2) 2 1 <
        falseDecodeProb (cpQuotGRSCode F 2 2 α) 2 1 := by
  have hrad_inf : TauCeti.gsAsymptoticRadius 3 2 = 1 := by
    rw [TauCeti.gsAsymptoticRadius_def]
    have hge : (1 : ℝ) ≤ Real.sqrt (((2 - 1) * 3 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hlt : Real.sqrt (((2 - 1) * 3 : ℕ) : ℝ) < (1 : ℝ) + 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [(Int.floor_eq_iff (z := 1)).mpr ⟨by exact_mod_cast hge, by exact_mod_cast hlt⟩]; norm_num
  have hC_mem : ∀ c : Fin 3 → F,
      c ∈ cpQuotGRSCode F 2 2 α ↔ ∃ a : F, c = fun i ↦ (α i : F) * a := by
    intro c; rw [mem_cpQuotGRSCode]
    refine ⟨fun ⟨g, hg, heval⟩ ↦ ⟨g.coeff 0, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨Polynomial.C a, ?_, ?_⟩⟩
    · have hg_const : g = Polynomial.C (g.coeff 0) := by
        ext m; rw [Polynomial.coeff_C]; rcases m with _ | m
        · simp
        · rw [ite_eq_right (Nat.succ_ne_zero m)]; rcases m with _ | m
          · simpa using (mem_cpQuotPolySubspace.mp hg).2 0
          · exact (Polynomial.degree_lt_iff_coeff_zero g 2).mp
              (Polynomial.mem_degreeLT.mp (mem_cpQuotPolySubspace.mp hg).1) (m + 2) (by omega)
      ext i
      calc c i = (α i : F) * g.eval (α i : F) := (heval i).symm
        _ = (α i : F) * (Polynomial.C (g.coeff 0)).eval (α i : F) :=
            congr_arg (fun p : Polynomial F ↦ (α i : F) * p.eval (α i : F)) hg_const
        _ = (α i : F) * g.coeff 0 := by simp
    · rw [mem_cpQuotPolySubspace]
      refine ⟨Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (by decide)), ?_⟩
      intro j; rw [Polynomial.coeff_C, ite_eq_right (by omega)]
    · intro i; simp [ha]
  obtain ⟨hcnt, hprb⟩ :=
    count_and_prob_of_const_code (by decide : 2 ≤ 3) α (cpQuotGRSCode F 2 2 α) hC_mem
  have hprob : falseDecodeProb (cpQuotGRSCode F 2 2 α) 2 1 = 1 / 3 := by
    rw [falseDecodeProb_eq_div_natCast, hprb, hcardF]; norm_num
  have havg : avgNonCasualCodewords (cpQuotGRSCode F 2 2 α) 2 1 = 1 / 3 := by
    rw [avgNonCasualCodewords_eq_div_natCast, hcnt, hcardF]; norm_num
  have hα' : Function.Injective (fun i : Fin 3 ↦ (α i : F)) :=
    fun _ _ h ↦ α.injective (Units.ext h)
  have hd : 3 - 2 + 1 ≤
      (TauCeti.grsCode (fun i ↦ (α i : F)) α 2 : Set (Fin 3 → F)).hammingMinDist := by
    rw [TauCeti.hammingMinDist_grsCode hα' α (by decide : 1 ≤ 2) (by decide : 2 ≤ 3),
      Fintype.card_fin]
  have hmcel := avgNonCasualCodewords_le_of_le_hammingMinDist
    (TauCeti.grsCode (fun i ↦ (α i : F)) α 2) (Fintype.card_fin 3) hcardF
    (by decide : 2 ≤ 4) hd (by decide : 2 ≤ 3) 1
  rw [show Finset.Icc (3 - 2 + 1 - 2) 1 = ({0, 1} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)] at hmcel; norm_num at hmcel
  have hbound : (Fintype.card F : ℝ) ^ (-1 - (2 / 2 : ℕ) : ℤ) *
      avgNonCasualCodewords (TauCeti.grsCode (fun i ↦ (α i : F)) α 2) 2 1 ≤ 5 / 24 := by
    rw [hcardF, show ((4 : ℕ) : ℝ) ^ (-1 - ((2 / 2 : ℕ) : ℤ)) = 1 / 16 by norm_num]; linarith
  exact ⟨hrad_inf, hprob, havg, hbound, by linarith⟩

/-- Concrete non-vacuity witness instantiating `bound2_gf4_counterexample` on
$\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$. -/
theorem exists_bound2_gf4_counterexample :
    ∃ (instF : Fintype (GaloisField 2 2)) (instD : DecidableEq (GaloisField 2 2))
      (α : Fin 3 ≃ (GaloisField 2 2)ˣ),
      @Fintype.card (GaloisField 2 2) instF = 4 ∧
        @falseDecodeProb (GaloisField 2 2) (Fin 3) _ instF instD _ _
          (cpQuotGRSCode (GaloisField 2 2) 2 2 α) 2 1 = 1 / 3 := by
  let instF := Fintype.ofFinite (GaloisField 2 2)
  let instD := Classical.typeDecidableEq (GaloisField 2 2)
  let instU := Fintype.ofFinite (GaloisField 2 2)ˣ
  have hcardF : @Fintype.card (GaloisField 2 2) instF = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have hcardU : @Fintype.card (GaloisField 2 2)ˣ instU = Fintype.card (Fin 3) := by
    have h1 := @Fintype.card_units (GaloisField 2 2) _ instF instD
    rw [Subsingleton.elim instU _]; exact h1.trans (by rw [hcardF, Fintype.card_fin])
  let α : Fin 3 ≃ (GaloisField 2 2)ˣ := (@Fintype.equivOfCardEq _ _ instU _ hcardU).symm
  exact ⟨instF, instD, α, hcardF,
    (@bound2_gf4_counterexample (GaloisField 2 2) _ instF instD hcardF α).2.1⟩

end Bound2Errata
end
end Papers.arxiv_2407_03606
