module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Papers.arxiv_2407_19934.Defs
public import Papers.arxiv_2407_19934.ExtensionTheorem

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Network Metrics and Non-Vacuity Witnesses

Formalization of the Appendix B network metrics (`pageRankStep`, `kendallTauNoTies`,
`motifDensity`, `corePeripheryScore`, `localClusteringCoeff`), Section III numerical count
(`totalInvCount_highschool_arithmetic`), and `Fin 5` non-vacuity witnesses (`fig1`/`fig2`) from
*Graph Fourier Transform Enhancement through Envelope Extensions* (`arXiv:2407.19934v1`) inside
`namespace Papers.arxiv_2407_19934` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Appendix B Metrics (`AppendixMetrics`)**:
  `pageRankStep`, `pageRankStep_eq_filter_sum`, `pageRankStep_nonneg`, `sum_pageRankStep_eq_one`,
  `sum_abs_pageRankStep_sub_le`, `pageRankStep_fixedPoint_unique`, `kendallConcordantCount`,
  `kendallDiscordantCount`, `kendallTauNoTies`, `kendallTauNoTies_eq_kendallTauB`,
  `kendallTauNoTies_mem_Icc`, `motifDensity`, `motifDensity_nonneg`, `motifDensity_le_one`,
  `motifDensity_mem_Icc`, `corePeripheryScore`, `corePeripheryScore_pos_iff`,
  `corePeripheryScore_nonpos_iff`, `corePeripheryScore_mem_Icc`, `localClusteringCoeff`,
  `localClusteringCoeff_nonneg`, `localClusteringCoeff_le_one`,
  `vertexClusteringCoeff_eq_localClusteringCoeff`.
- **Non-Vacuity Witnesses (`NonVacuityWitnesses`)**:
  `lineDigraph_adjMatrix`, `lineShiftMatrix_five_pow_five_eq_zero`,
  `not_isNonsingularDigraph_lineDigraph_five`, `isAdmissibleExtension_lineDigraph_five_cycle`,
  `totalInvCount_highschool_arithmetic`.

## Source correspondence

- `Invertibility.tex`:
  - Section I.B / Figures `fig1.png`, `fig2.png` (L182–L242): `lineDigraph 5`, `Cay(ℤ_5, {1})`.
  - Section III (L685): `totalInvCount_highschool_arithmetic`.
  - Appendix B (L953–L1024): `pageRankStep`, `kendallTauNoTies`, `motifDensity`,
    `corePeripheryScore`, `localClusteringCoeff`.
-/

public section

namespace Papers.arxiv_2407_19934

open scoped BigOperators

/-! ### Appendix B: Network Metrics -/

section AppendixMetrics

open PaperLib

/-- One step of PageRank iteration on a finite digraph `D` with damping factor `d`
(Appendix B, L955–965). -/
noncomputable def pageRankStep {V : Type*} [Fintype V]
    (D : Digraph V) (d : ℝ) (r : V → ℝ) (i : V) : ℝ := by
  classical
  exact (1 - d) / (Fintype.card V : ℝ) +
    d * ∑ j ∈ Finset.univ.filter (fun j ↦ D.Adj j i), r j / (D.outDegree j : ℝ)

/-- Definitional expansion of `pageRankStep`. -/
lemma pageRankStep_def {V : Type*} [Fintype V]
    (D : Digraph V) (d : ℝ) (r : V → ℝ) (i : V) :
    pageRankStep D d r i =
      by classical
        exact (1 - d) / (Fintype.card V : ℝ) +
          d * ∑ j ∈ Finset.univ.filter (fun j ↦ D.Adj j i), r j / (D.outDegree j : ℝ) := by
  rfl

/-- Evaluation of `pageRankStep` using any `DecidableRel D.Adj` instance. -/
theorem pageRankStep_eq_filter_sum {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (d : ℝ) (r : V → ℝ) (i : V) :
    pageRankStep D d r i =
      (1 - d) / (Fintype.card V : ℝ) +
        d * ∑ j ∈ Finset.univ.filter (fun j ↦ D.Adj j i), r j / (D.outDegree j : ℝ) := by
  classical
  rw [pageRankStep_def]
  congr 2
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

private lemma pageRankStep_eq_ite_sum {V : Type*} [Fintype V]
    (D : Digraph V) (d : ℝ) (r : V → ℝ) (i : V) :
    pageRankStep D d r i =
      by classical
        exact (1 - d) / (Fintype.card V : ℝ) +
          d * ∑ j : V, if D.Adj j i then r j / (D.outDegree j : ℝ) else 0 := by
  classical
  rw [pageRankStep_def, Finset.sum_filter]

/-- `pageRankStep` preserves nonnegativity when `0 ≤ d ≤ 1`. -/
theorem pageRankStep_nonneg {V : Type*} [Fintype V] {D : Digraph V} {d : ℝ} {r : V → ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr : ∀ j : V, 0 ≤ r j) (i : V) :
    0 ≤ pageRankStep D d r i := by
  rw [pageRankStep_eq_ite_sum]
  refine add_nonneg (div_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg _)) ?_
  refine mul_nonneg hd0 (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact div_nonneg (hr j) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `pageRankStep` preserves total probability `1` when every vertex has positive outdegree. -/
theorem sum_pageRankStep_eq_one {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hout : ∀ j : V, 0 < D.outDegree j) (d : ℝ) {r : V → ℝ} (hr : ∑ j : V, r j = 1) :
    ∑ i : V, pageRankStep D d r i = 1 := by
  classical
  simp_rw [pageRankStep_eq_ite_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hcard, Finset.sum_comm]
  have hswap :
      (∑ j : V, ∑ i : V, if D.Adj j i then r j / (D.outDegree j : ℝ) else 0) =
        ∑ j : V, r j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum :
        (∑ i : V, if D.Adj j i then r j / (D.outDegree j : ℝ) else 0) =
          (D.outDegree j : ℝ) * (r j / (D.outDegree j : ℝ)) := by
      rw [D.outDegree_eq_card_filter j, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hout j).ne')]
  rw [hswap, hr, mul_one]
  ring

/-- `ℓ¹` Lipschitz contraction of `pageRankStep` with constant `d` (`0 ≤ d`). -/
theorem sum_abs_pageRankStep_sub_le {V : Type*} [Fintype V] (D : Digraph V) {d : ℝ}
    (hd : 0 ≤ d) (r₁ r₂ : V → ℝ) :
    ∑ i : V, |pageRankStep D d r₁ i - pageRankStep D d r₂ i| ≤ d * ∑ j : V, |r₁ j - r₂ j| := by
  classical
  have hpt (i : V) :
      |pageRankStep D d r₁ i - pageRankStep D d r₂ i| ≤
        d * ∑ j : V, if D.Adj j i then |r₁ j - r₂ j| / (D.outDegree j : ℝ) else 0 := by
    rw [pageRankStep_eq_ite_sum, pageRankStep_eq_ite_sum]
    have hdiff :
        ((1 - d) / (Fintype.card V : ℝ) +
            d * ∑ j : V, if D.Adj j i then r₁ j / (D.outDegree j : ℝ) else 0) -
          ((1 - d) / (Fintype.card V : ℝ) +
            d * ∑ j : V, if D.Adj j i then r₂ j / (D.outDegree j : ℝ) else 0) =
          d * ∑ j : V, if D.Adj j i then (r₁ j - r₂ j) / (D.outDegree j : ℝ) else 0 := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hdiff, abs_mul, abs_of_nonneg hd]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hd
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [abs_div, Nat.abs_cast]
    · rw [abs_zero]
  calc
    ∑ i : V, |pageRankStep D d r₁ i - pageRankStep D d r₂ i|
        ≤ ∑ i : V, d * ∑ j : V, if D.Adj j i then |r₁ j - r₂ j| / (D.outDegree j : ℝ) else 0 :=
          Finset.sum_le_sum fun i _ ↦ hpt i
    _ = d * ∑ j : V, ∑ i : V, if D.Adj j i then |r₁ j - r₂ j| / (D.outDegree j : ℝ) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ d * ∑ j : V, |r₁ j - r₂ j| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hd
          rw [← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun i : V ↦ D.Adj j i).card = D.outDegree j :=
            (D.outDegree_eq_card_filter j).symm
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          by_cases hj : D.outDegree j = 0
          · simp [hj, abs_nonneg]
          · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hj)]

/-- Uniqueness of the PageRank fixed point on any finite digraph whenever `0 ≤ d < 1`. -/
theorem pageRankStep_fixedPoint_unique {V : Type*} [Fintype V] (D : Digraph V) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) {r₁ r₂ : V → ℝ}
    (hr₁ : pageRankStep D d r₁ = r₁) (hr₂ : pageRankStep D d r₂ = r₂) :
    r₁ = r₂ := by
  have hle := sum_abs_pageRankStep_sub_le D hd0 r₁ r₂
  rw [hr₁, hr₂] at hle
  have hnonneg : 0 ≤ ∑ j : V, |r₁ j - r₂ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hzero : ∑ j : V, |r₁ j - r₂ j| = 0 := by nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hzero
  ext j
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall j (Finset.mem_univ j)))

/-- Number of concordant pairs `(i, j)` with `i < j` and `(x i - x j)(y i - y j) > 0`. -/
noncomputable def kendallConcordantCount {n : ℕ} (x y : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ 0 < (x p.1 - x p.2) * (y p.1 - y p.2)).card

/-- Definitional expansion of `kendallConcordantCount`. -/
lemma kendallConcordantCount_def {n : ℕ} (x y : Fin n → ℝ) :
    kendallConcordantCount x y =
      by classical
        exact (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ 0 < (x p.1 - x p.2) * (y p.1 - y p.2)).card := by
  rfl

/-- Number of discordant pairs `(i, j)` with `i < j` and `(x i - x j)(y i - y j) < 0`. -/
noncomputable def kendallDiscordantCount {n : ℕ} (x y : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (x p.1 - x p.2) * (y p.1 - y p.2) < 0).card

/-- Definitional expansion of `kendallDiscordantCount`. -/
lemma kendallDiscordantCount_def {n : ℕ} (x y : Fin n → ℝ) :
    kendallDiscordantCount x y =
      by classical
        exact (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (x p.1 - x p.2) * (y p.1 - y p.2) < 0).card := by
  rfl

/-- Tie-free Kendall's tau formula (Appendix B, L968–975):
`(C - D) / Nat.choose n 2`. -/
noncomputable def kendallTauNoTies {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ((kendallConcordantCount x y : ℝ) - (kendallDiscordantCount x y : ℝ)) / (Nat.choose n 2 : ℝ)

/-- Definitional expansion of `kendallTauNoTies`. -/
lemma kendallTauNoTies_def {n : ℕ} (x y : Fin n → ℝ) :
    kendallTauNoTies x y =
      ((kendallConcordantCount x y : ℝ) - (kendallDiscordantCount x y : ℝ)) /
        (Nat.choose n 2 : ℝ) := by
  rfl

private lemma card_lt_pairs_eq_choose (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = Nat.choose n 2 := by
  have htwice :
      2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card := by
    have hdisj :
        Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
    have hunion :
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
            (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hswap :
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
      Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, by simpa using hp, by simp⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
  have hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card + n = n * n := by
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      refine (Finset.card_bij (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
        (t := (Finset.univ : Finset (Fin n))) (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)).trans
        (Finset.card_fin n)
      have hp1 := (Finset.mem_filter.mp hp₁).2
      have hp2 := (Finset.mem_filter.mp hp₂).2
      ext <;> [exact congrArg Fin.val h; exact congrArg Fin.val (hp1.symm.trans (h.trans hp2))]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p ↦ p.1 ≠ p.2)
    simpa [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hsplit
  have hch := Nat.choose_two_right n
  have hmul : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [hch]
    have hdvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        simp only [Nat.add_sub_cancel]
        ring
    exact Nat.mul_div_cancel' hdvd
  have hnn : n * n = n * (n - 1) + n := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma kendallPairNonTies_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    ProbabilityTheory.kendallPairNonTies x = 2 * (Nat.choose n 2 : ℝ) := by
  classical
  rw [ProbabilityTheory.kendallPairNonTies_def,
    ← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦ (Real.sign (x p.1 - x p.2)) ^ 2)]
  have hpt (p : Fin n × Fin n) :
      (Real.sign (x p.1 - x p.2)) ^ 2 = if p.1 ≠ p.2 then (1 : ℝ) else 0 := by
    by_cases hp : p.1 = p.2
    · rw [hp, sub_self, Real.sign_zero]
      simp
    · have hne : x p.1 - x p.2 ≠ 0 := sub_ne_zero.mpr (hx.ne hp)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hp, Real.sign_of_neg hlt]
      · simp [hp, Real.sign_of_pos hgt]
  simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  have hunion :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hswap :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa using hp, by simp⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, card_lt_pairs_eq_choose]
  push_cast
  ring

private lemma kendallConcordanceDiff_of_injective {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ProbabilityTheory.kendallConcordanceDiff x y =
      2 * ((kendallConcordantCount x y : ℝ) - (kendallDiscordantCount x y : ℝ)) := by
  classical
  let f : Fin n × Fin n → ℝ := fun p ↦ Real.sign (x p.1 - x p.2) * Real.sign (y p.1 - y p.2)
  rw [ProbabilityTheory.kendallConcordanceDiff_def, ← Fintype.sum_prod_type (f := f)]
  have hsymm (p : Fin n × Fin n) : f p.swap = f p := by
    simp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub (x p.2), Real.sign_neg, ← neg_sub (y p.2), Real.sign_neg]
    ring
  have hsplit :
      (∑ p : Fin n × Fin n, f p) =
        (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2, f p) +
          (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1, f p) := by
    have hdisj :
        Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
    have hdiag :
        ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2, f p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpeq := (Finset.mem_filter.mp hp).2
      simp [f, hpeq]
    have hpart :
        (∑ p : Fin n × Fin n, f p) =
          (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2, f p) +
            ((∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2, f p) +
              (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1, f p)) := by
      have hunion :
          (Finset.univ : Finset (Fin n × Fin n)) =
            (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
              ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
                (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i j with h | h | h <;> simp [h]
      have hdisj2 :
          Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
            ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
              (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_filter.mpr fun p _ heq hlt ↦
            by rw [heq] at hlt; exact lt_irrefl _ hlt,
          Finset.disjoint_filter.mpr fun p _ heq hgt ↦
            by rw [heq] at hgt; exact lt_irrefl _ hgt⟩
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj]
    rw [hpart, hdiag, zero_add]
  have hswap_sum :
      (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1, f p) =
        ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2, f p :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa using hp, by simp⟩) (fun p _ ↦ (hsymm p).symm)
  rw [hsplit, hswap_sum, ← two_mul]
  congr 1
  have hpt :
      ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        f p = (if 0 < (x p.1 - x p.2) * (y p.1 - y p.2) then (1 : ℝ) else 0) -
          (if (x p.1 - x p.2) * (y p.1 - y p.2) < 0 then (1 : ℝ) else 0) := by
    intro p hp
    have hlt := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := hlt.ne
    have hxne : x p.1 - x p.2 ≠ 0 := sub_ne_zero.mpr (hx.ne hne)
    have hyne : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr (hy.ne hne)
    rcases lt_or_gt_of_ne hxne with hx1 | hx1 <;>
      rcases lt_or_gt_of_ne hyne with hy1 | hy1
    · have hpos : 0 < (x p.1 - x p.2) * (y p.1 - y p.2) := mul_pos_of_neg_of_neg hx1 hy1
      simp [f, Real.sign_of_neg hx1, Real.sign_of_neg hy1, hpos, hpos.not_gt]
    · have hneg : (x p.1 - x p.2) * (y p.1 - y p.2) < 0 := mul_neg_of_neg_of_pos hx1 hy1
      simp [f, Real.sign_of_neg hx1, Real.sign_of_pos hy1, hneg, hneg.not_gt]
    · have hneg : (x p.1 - x p.2) * (y p.1 - y p.2) < 0 := mul_neg_of_pos_of_neg hx1 hy1
      simp [f, Real.sign_of_pos hx1, Real.sign_of_neg hy1, hneg, hneg.not_gt]
    · have hpos : 0 < (x p.1 - x p.2) * (y p.1 - y p.2) := mul_pos hx1 hy1
      simp [f, Real.sign_of_pos hx1, Real.sign_of_pos hy1, hpos, hpos.not_gt]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, kendallConcordantCount_def,
    kendallDiscordantCount_def, Finset.card_filter, Finset.card_filter, Finset.sum_filter,
    Finset.sum_filter]
  push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> split_ifs <;> simp_all

/-- Bridge between the tie-free Kendall's tau formula `kendallTauNoTies` and
`ProbabilityTheory.kendallTauB` when both `x, y : Fin n → ℝ` are injective. -/
theorem kendallTauNoTies_eq_kendallTauB {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    kendallTauNoTies x y = ProbabilityTheory.kendallTauB x y := by
  rw [ProbabilityTheory.kendallTauB_def, kendallConcordanceDiff_of_injective hx hy,
    kendallPairNonTies_of_injective hx, kendallPairNonTies_of_injective hy,
    Real.sqrt_mul_self (by positivity), kendallTauNoTies_def, mul_div_mul_left _ _ two_ne_zero]

/-- Whenever `x, y : Fin n → ℝ` are injective, `kendallTauNoTies x y ∈ Set.Icc (-1) 1`. -/
theorem kendallTauNoTies_mem_Icc {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    kendallTauNoTies x y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [kendallTauNoTies_eq_kendallTauB hx hy]
  exact ProbabilityTheory.kendallTauB_mem_Icc x y

/-- Motif density `n_M / N_G` (Appendix B, L979–988). -/
noncomputable def motifDensity (n_M N_G : ℕ) : ℝ :=
  (n_M : ℝ) / (N_G : ℝ)

/-- Definitional expansion of `motifDensity`. -/
lemma motifDensity_def (n_M N_G : ℕ) : motifDensity n_M N_G = (n_M : ℝ) / (N_G : ℝ) := by
  rfl

/-- `motifDensity` is nonnegative. -/
theorem motifDensity_nonneg (n_M N_G : ℕ) : 0 ≤ motifDensity n_M N_G := by
  rw [motifDensity_def]
  positivity

/-- When `n_M ≤ N_G`, `motifDensity n_M N_G ≤ 1`. -/
theorem motifDensity_le_one {n_M N_G : ℕ} (h : n_M ≤ N_G) : motifDensity n_M N_G ≤ 1 := by
  rw [motifDensity_def]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg N_G)

/-- When `n_M ≤ N_G`, `motifDensity n_M N_G ∈ Set.Icc 0 1`. -/
theorem motifDensity_mem_Icc {n_M N_G : ℕ} (h : n_M ≤ N_G) :
    motifDensity n_M N_G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨motifDensity_nonneg n_M N_G, motifDensity_le_one h⟩

/-- Core-periphery score `(k - kbar) / (k + kbar)` (Appendix B, L998–1007). -/
noncomputable def corePeripheryScore (k kbar : ℝ) : ℝ :=
  (k - kbar) / (k + kbar)

/-- Definitional expansion of `corePeripheryScore`. -/
lemma corePeripheryScore_def (k kbar : ℝ) :
    corePeripheryScore k kbar = (k - kbar) / (k + kbar) := by
  rfl

/-- Core node characterization: for `0 < k + kbar`, `corePeripheryScore k kbar > 0 ↔ kbar < k`. -/
theorem corePeripheryScore_pos_iff {k kbar : ℝ} (hpos : 0 < k + kbar) :
    0 < corePeripheryScore k kbar ↔ kbar < k := by
  rw [corePeripheryScore_def, div_pos_iff_of_pos_right hpos, sub_pos]

/-- Periphery node characterization: for `0 < k + kbar`,
`corePeripheryScore k kbar ≤ 0 ↔ k ≤ kbar`. -/
theorem corePeripheryScore_nonpos_iff {k kbar : ℝ} (hpos : 0 < k + kbar) :
    corePeripheryScore k kbar ≤ 0 ↔ k ≤ kbar := by
  rw [corePeripheryScore_def, div_nonpos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro hk
    exact Or.inr ⟨sub_nonpos.mpr hk, hpos.le⟩

/-- When `0 ≤ k`, `0 ≤ kbar`, and `0 < k + kbar`, `corePeripheryScore k kbar ∈ Set.Icc (-1) 1`. -/
theorem corePeripheryScore_mem_Icc {k kbar : ℝ} (hk : 0 ≤ k) (hkbar : 0 ≤ kbar)
    (hpos : 0 < k + kbar) :
    corePeripheryScore k kbar ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [corePeripheryScore_def, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith

/-- Local clustering coefficient `2 * e / (k * (k - 1))` (Appendix B, L1012–1023). -/
noncomputable def localClusteringCoeff (e k : ℕ) : ℝ :=
  (2 * (e : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1))

/-- Definitional expansion of `localClusteringCoeff`. -/
lemma localClusteringCoeff_def (e k : ℕ) :
    localClusteringCoeff e k = (2 * (e : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rfl

private lemma nat_mul_pred_cast (k : ℕ) :
    ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- `localClusteringCoeff e k` is always nonnegative. -/
theorem localClusteringCoeff_nonneg (e k : ℕ) : 0 ≤ localClusteringCoeff e k := by
  rw [localClusteringCoeff_def, ← nat_mul_pred_cast k]
  positivity

/-- When `e ≤ k * (k - 1) / 2`, `localClusteringCoeff e k ≤ 1`. -/
theorem localClusteringCoeff_le_one {e k : ℕ} (h : e ≤ k * (k - 1) / 2) :
    localClusteringCoeff e k ≤ 1 := by
  rw [localClusteringCoeff_def, ← nat_mul_pred_cast k]
  have h2e : 2 * e ≤ k * (k - 1) := by omega
  exact div_le_one_of_le₀ (by exact_mod_cast h2e) (Nat.cast_nonneg _)

/-- Bridge to `SimpleGraph.vertexClusteringCoeff`: for every vertex `v` of a finite simple graph
`G`, `G.vertexClusteringCoeff v` equals `localClusteringCoeff` evaluated at the neighbor-induced
edge count and `G.degree v`. -/
theorem vertexClusteringCoeff_eq_localClusteringCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.vertexClusteringCoeff v =
      localClusteringCoeff (G.induce (G.neighborSet v)).edgeFinset.card (G.degree v) := by
  classical
  have hcard :
      (G.induce (G.neighborSet v)).edgeFinset.card =
        (@SimpleGraph.edgeFinset _ (G.induce (G.neighborSet v))
          (SimpleGraph.fintypeEdgeSet _)).card := by
    congr 1
  rw [SimpleGraph.vertexClusteringCoeff_def,
    SimpleGraph.triangleCountAt_eq_two_mul_card_edgeFinset_induce, localClusteringCoeff_def,
    ← nat_mul_pred_cast (G.degree v)]
  push_cast
  congr 2

end AppendixMetrics

/-! ### Non-Vacuity Witnesses (`Fin 5` line/cycle digraphs and Sec III arithmetic) -/

section NonVacuityWitnesses

/-- The adjacency matrix of `lineDigraph N` is `lineShiftMatrix N`. -/
theorem lineDigraph_adjMatrix (N : ℕ) :
    (lineDigraph N).adjMatrix ℂ = lineShiftMatrix N := by
  classical
  ext i j
  simp [Digraph.adjMatrix_apply, lineDigraph_adj, lineShiftMatrix_apply]

/-- Non-vacuity witness (`fig1`/`fig2`): `(lineShiftMatrix 5) ^ 5 = 0`. -/
theorem lineShiftMatrix_five_pow_five_eq_zero :
    (lineShiftMatrix 5) ^ 5 = 0 := by
  rw [lineShiftMatrix_def]
  exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero 5

/-- Non-vacuity witness (`fig2`): `lineDigraph 5` is singular (`¬ IsNonsingularDigraph`). -/
theorem not_isNonsingularDigraph_lineDigraph_five :
    ¬ IsNonsingularDigraph (lineDigraph 5) := by
  intro hns
  have hunit := (hns.isDiagonalizable_and_isUnit).2
  rw [lineDigraph_adjMatrix] at hunit
  have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hpow0 : ((lineShiftMatrix 5).det) ^ 5 = 0 := by
    rw [← Matrix.det_pow, lineShiftMatrix_five_pow_five_eq_zero, Matrix.det_zero]
  exact (pow_ne_zero 5 hdet_unit.ne_zero) hpow0

/-- Non-vacuity witness (`fig1`/`fig2`): `Cay(ℤ_5, {1})` is an admissible extension of
`lineDigraph 5`. -/
theorem isAdmissibleExtension_lineDigraph_five_cycle :
    IsAdmissibleExtension (lineDigraph 5) (cayleyDigraphZMod 5 ({1} : Set (ZMod 5))) := by
  obtain ⟨G_e, hGe, rfl⟩ := exists_isAdmissibleExtension_lineDigraph 5
  exact hGe

/-- Arithmetic verification for the Illinois high-school friendship digraph (Sec. III, L685):
`Total_Inv = 15495 * 5 * 4! = 1859400`. -/
theorem totalInvCount_highschool_arithmetic :
    15495 * 5 * Nat.factorial 4 = 1859400 := by
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2407_19934

end
