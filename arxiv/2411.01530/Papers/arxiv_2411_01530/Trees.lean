module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Knor, Riste Škrekovski, Slobodan
   Filipovski, Darko Dimitrov, "Extremizing antiregular graphs by modifying total
   $\sigma$-irregularity", arXiv:2411.01530, https://arxiv.org/abs/2411.01530. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic

/-!
# Minimum Total Power $\sigma$-Irregularity Among Trees

Lean 4 formalization (under standard Lean axioms) of Section 2.2 (Trees) of
M. Knor, R. Škrekovski, S. Filipovski, and D. Dimitrov, *"Extremizing antiregular graphs by
modifying total $\sigma$-irregularity"* (`arXiv:2411.01530`, `irreg-revision.tex`,
lines 322–377):

1. **Path vs. star threshold** (`treeThreshold`): exact characterization of when $\sigma_t^p(P_n)$
   is smaller than, equal to, or larger than $\sigma_t^p(S_n)$ relative to
   $p^*(n) = \log_{n - 2}\!\left(\frac{2n - 4}{n - 1}\right)$ for $n \ge 4$ and $p > 0$.
2. **Structural tree lower bound**: every $n$-vertex tree ($n \ge 4$, $p > 0$) not isomorphic to
   `pathGraph n` or `starGraph ⟨0, _⟩` satisfies
   $\sigma_t^p(P_n) < \sigma_t^p(T)$ strictly, via a partition into leaves and non-leaves,
   the handshake identity, and the distinct-degree pair bound.
3. **Minimization theorem**: full characterization of trees minimizing
   `sigmaTotalPowerIrregularity p` across all three exponent regimes ($p > p^*(n)$, $p = p^*(n)$,
   and $0 < p < p^*(n)$), together with the strict second-minimum property of `pathGraph n` when
   $0 < p < p^*(n)$.
4. **Prose remark counterexample and sharp repair**: disproof of the $f(n) = 1/n$ remark for all
   $n \ge 5$ (both $1/n < p^*(n)$ and $\sigma_t^{1/n}(S_n) < \sigma_t^{1/n}(Y_n)$ hold) together
   with the sharp repair $\sigma_t^p(Y_n) < \sigma_t^p(S_n)$ and $p^*(n) < p$ for all $n \ge 5$
   and $p \ge 1$.
5. **Open maximization problem** (`\label{prob:max_tree}`, `ProblemMaxTree`): canonical `Prop`
   predicate for the open problem of determining trees maximizing $\sigma_t^{f(n)}$ when $f(n) > 0$
   with $f(n) \to 0$.
6. **Concrete `[Nontrivial]` witnesses**: explicit evaluations and minimizer verifications at
   $n = 4$ and $n = 5$ on `pathGraph`, `starGraph`, and `subdividedClawFin 5`.

## Main declarations

- `Papers.arxiv_2411_01530.treeThreshold`, `Papers.arxiv_2411_01530.treeThreshold_pos`,
  `Papers.arxiv_2411_01530.treeThreshold_lt_one`.
- `Papers.arxiv_2411_01530.sigmaTotalPowerIrregularity_pathGraph_lt_starGraph_iff`,
  `Papers.arxiv_2411_01530.sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff`,
  `Papers.arxiv_2411_01530.sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff`.
- `Papers.arxiv_2411_01530.IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso`,
  `Papers.arxiv_2411_01530.IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph`.
- `Papers.arxiv_2411_01530.thm_min_tree_gt`, `Papers.arxiv_2411_01530.thm_min_tree_eq`,
  `Papers.arxiv_2411_01530.thm_min_tree_lt`,
  `Papers.arxiv_2411_01530.thm_min_tree_second_min`.
- `Papers.arxiv_2411_01530.one_div_lt_treeThreshold`,
  `Papers.arxiv_2411_01530.starGraph_lt_subdividedClawFin_one_div`,
  `Papers.arxiv_2411_01530.remark_one_over_n_counterexample`,
  `Papers.arxiv_2411_01530.subdividedClawFin_lt_starGraph_of_one_le`,
  `Papers.arxiv_2411_01530.subdividedClawFin_lt_starGraph_one`.
- `Papers.arxiv_2411_01530.ProblemMaxTree`, `Papers.arxiv_2411_01530.ProblemMaxTree_def`,
  `Papers.arxiv_2411_01530.ProblemMaxTree_iff`.

## Source correspondence

Corresponds to `irreg-revision.tex`, Section 2.2 (lines 322–377):
- `\label{thm:min_tree}` (lines 328–364): `treeThreshold`, comparison lemmas,
  `IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso`,
  `IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph`, `thm_min_tree_gt`,
  `thm_min_tree_eq`, `thm_min_tree_lt`, and `thm_min_tree_second_min`.
- Prose remark (line 368): `one_div_lt_treeThreshold`,
  `starGraph_lt_subdividedClawFin_one_div`, `remark_one_over_n_counterexample`,
  `subdividedClawFin_lt_starGraph_of_one_le`, `subdividedClawFin_lt_starGraph_one`.
- `\label{prob:max_tree}` (lines 372–376): `ProblemMaxTree`, `ProblemMaxTree_def`,
  `ProblemMaxTree_iff`.

## Formalization Notes

- Prose remark after `\label{thm:min_tree}` (`irreg-revision.tex:368`): the remark gives
  $f(n) = 1/n$ ($n \ge 5$) as an example with $f(n) > \log_{n-2}\!\left(\frac{2n-4}{n-1}\right)$
  and $\sigma_t^{f(n)}(Y_n) < \sigma_t^{f(n)}(S_n)$. For every $n \ge 5$, both claims fail:
  $1/n < p^*(n)$ (`one_div_lt_treeThreshold`) and
  $\sigma_t^{1/n}(S_n) < \sigma_t^{1/n}(Y_n)$ (`starGraph_lt_subdividedClawFin_one_div`),
  witnessed concretely at $n = 5$ (`remark_one_over_n_counterexample`). The remark holds under the
  strengthened condition $p \ge 1$ (`subdividedClawFin_lt_starGraph_of_one_le`, and in particular
  $f(n) = 1$ in `subdividedClawFin_lt_starGraph_one`).
-/

@[expose] public section

namespace Papers.arxiv_2411_01530

open SimpleGraph
open scoped Finset

/-! ### 0. Shared Private Helpers -/

section TreeHelpers

private lemma iso_starGraph_zero_of_card_eq {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = n) (c : V) :
    Nonempty (starGraph c ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let e' : V ≃ Fin n := e.trans (Equiv.swap (e c) (⟨0, by omega⟩ : Fin n))
  have hc0 : e' c = ⟨0, by omega⟩ := by simp [e']
  refine ⟨⟨e', ?_⟩⟩
  intro u v
  simp only [starGraph_adj, e'.injective.ne_iff]
  rw [← hc0, e'.apply_eq_iff_eq, e'.apply_eq_iff_eq]

private lemma degree_pathGraph_le_two (n : ℕ) (u : Fin n) :
    (pathGraph n).degree u ≤ 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hsub : (pathGraph n).neighborFinset u ⊆
      ({⟨u.val - 1, by omega⟩, ⟨min (u.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro v hv
    rw [mem_neighborFinset, pathGraph_adj] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma isTree_comap_equiv {V W : Type*} (e : V ≃ W) {G : SimpleGraph W}
    (hG : G.IsTree) : (G.comap e).IsTree :=
  (Iso.comap e G).isTree_iff.mpr hG

private lemma three_div_two_le_threshold_arg {n : ℕ} (hn : 5 ≤ n) :
    (3 / 2 : ℝ) ≤ (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := by
  have hnR : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma sub_two_lt_three_div_two_pow {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) - 2 < (3 / 2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk
    calc ((k + 1 : ℕ) : ℝ) - 2
        = (k : ℝ) - 1 := by push_cast; ring
      _ < (3 / 2 : ℝ) * ((k : ℝ) - 2) := by linarith
      _ < (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by gcongr
      _ = (3 / 2 : ℝ) ^ (k + 1) := by ring

private lemma sub_two_lt_seven_div_four_pow {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) - 2 < (7 / 4 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk
    calc ((k + 1 : ℕ) : ℝ) - 2
        = (k : ℝ) - 1 := by push_cast; ring
      _ < (7 / 4 : ℝ) * ((k : ℝ) - 2) := by linarith
      _ < (7 / 4 : ℝ) * (7 / 4 : ℝ) ^ k := by gcongr
      _ = (7 / 4 : ℝ) ^ (k + 1) := by ring

end TreeHelpers

/-! ### 1. Path vs. Star Threshold and Exact Comparison -/

section Threshold

/-- The threshold exponent $p^*(n) = \log_{n - 2}\!\left(\frac{2n - 4}{n - 1}\right)$
separating the path $P_n$ and the star $S_n$ with respect to $\sigma_t^p$ for $n \ge 4$. -/
noncomputable def treeThreshold (n : ℕ) : ℝ :=
  Real.logb ((n : ℝ) - 2) ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1))

/-- Definitional unfolding of `treeThreshold`. -/
theorem treeThreshold_def (n : ℕ) :
    treeThreshold n = Real.logb ((n : ℝ) - 2) ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1)) := rfl

/-- For `4 ≤ n`, `treeThreshold n` is strictly positive. -/
theorem treeThreshold_pos {n : ℕ} (hn : 4 ≤ n) : 0 < treeThreshold n := by
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [treeThreshold_def]
  refine Real.logb_pos (by linarith) ?_
  rw [one_lt_div (by linarith)]
  linarith

/-- For `4 ≤ n`, `treeThreshold n` is strictly less than `1`. -/
theorem treeThreshold_lt_one {n : ℕ} (hn : 4 ≤ n) : treeThreshold n < 1 := by
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hb : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hxpos : 0 < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [treeThreshold_def, Real.logb_lt_iff_lt_rpow hb hxpos, Real.rpow_one,
    div_lt_iff₀ (by linarith)]
  nlinarith

/-- For `4 ≤ n` and `0 < p`, `P_n` has strictly smaller $\sigma_t^p$ than `S_n` iff
`treeThreshold n < p`. -/
theorem sigmaTotalPowerIrregularity_pathGraph_lt_starGraph_iff {n : ℕ}
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    (pathGraph n).sigmaTotalPowerIrregularity p <
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p ↔
      treeThreshold n < p := by
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hb : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hxpos : 0 < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by omega) hp,
    sigmaTotalPowerIrregularity_starGraph_center _ (by simp; omega) hp]
  simp only [Fintype.card_fin]
  calc 2 * ((n : ℝ) - 2) < ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ p
      ↔ (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) < ((n : ℝ) - 2) ^ p := by
          rw [div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
    _ ↔ treeThreshold n < p := by
          rw [treeThreshold_def, Real.logb_lt_iff_lt_rpow hb hxpos]

/-- For `4 ≤ n` and `0 < p`, `P_n` and `S_n` have equal $\sigma_t^p$ iff
`p = treeThreshold n`. -/
theorem sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff {n : ℕ}
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    (pathGraph n).sigmaTotalPowerIrregularity p =
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p ↔
      p = treeThreshold n := by
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hbpos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hbne : (n : ℝ) - 2 ≠ 1 := by linarith
  have hxpos : 0 < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by omega) hp,
    sigmaTotalPowerIrregularity_starGraph_center _ (by simp; omega) hp]
  simp only [Fintype.card_fin]
  calc 2 * ((n : ℝ) - 2) = ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ p
      ↔ (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) = ((n : ℝ) - 2) ^ p := by
          rw [div_eq_iff (by linarith : (n : ℝ) - 1 ≠ 0)]
          constructor <;> intro h <;> linarith
    _ ↔ p = treeThreshold n := by
          rw [treeThreshold_def, eq_comm, ← Real.logb_eq_iff_rpow_eq hbpos hbne hxpos, eq_comm]

/-- For `4 ≤ n` and `0 < p`, `S_n` has strictly smaller $\sigma_t^p$ than `P_n` iff
`p < treeThreshold n`. -/
theorem sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff {n : ℕ}
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) :
    (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p <
        (pathGraph n).sigmaTotalPowerIrregularity p ↔
      p < treeThreshold n := by
  have hnR : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hb : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hxpos : 0 < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by omega) hp,
    sigmaTotalPowerIrregularity_starGraph_center _ (by simp; omega) hp]
  simp only [Fintype.card_fin]
  calc ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ p < 2 * ((n : ℝ) - 2)
      ↔ ((n : ℝ) - 2) ^ p < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := by
          rw [lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
    _ ↔ p < treeThreshold n := by
          rw [treeThreshold_def, Real.lt_logb_iff_rpow_lt hb hxpos]

end Threshold

/-! ### 2. Structural Tree Lower Bound -/

section TreeLowerBound

/-- For `4 ≤ n`, `pathGraph n` and `starGraph ⟨0, _⟩` are not isomorphic. -/
theorem not_nonempty_iso_pathGraph_starGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (pathGraph n ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  rintro ⟨e⟩
  have hdeg := e.symm.degree_eq ⟨0, by omega⟩
  rw [degree_starGraph_center, Fintype.card_fin] at hdeg
  have hle := degree_pathGraph_le_two n (e.symm ⟨0, by omega⟩)
  omega

/-- Every `n`-vertex tree (`4 ≤ n`, `p > 0`) that is isomorphic neither to `pathGraph n` nor to
`starGraph ⟨0, _⟩` has $\sigma_t^p(T)$ strictly greater than $\sigma_t^p(P_n)$. -/
theorem IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {p : ℝ} (hp : 0 < p)
    (hnotP : ¬ Nonempty (T ≃g pathGraph n))
    (hnotS : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n))) :
    (pathGraph n).sigmaTotalPowerIrregularity p < T.sigmaTotalPowerIrregularity p := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦
    hT.connected.preconnected.degree_pos_of_nontrivial v
  let L : Finset V := Finset.univ.filter fun v ↦ T.degree v = 1
  let I : Finset V := Finset.univ.filter fun v ↦ 2 ≤ T.degree v
  have hdisj : Disjoint L I := Finset.disjoint_left.mpr fun v hvL hvI ↦ by
    have h1 := (Finset.mem_filter.mp hvL).2
    have h2 := (Finset.mem_filter.mp hvI).2
    omega
  have hunion : L ∪ I = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L, I]
    have h1 := hdeg_pos v
    omega
  have hcardLI : #L + #I = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hsum_deg : ∑ v : V, T.degree v + 2 = 2 * n := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    omega
  have hsum_split : #L + ∑ v ∈ I, T.degree v + 2 = 2 * n := by
    have hL : ∑ v ∈ L, T.degree v = #L := by
      calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
            Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = #L := by simp
    have hpart : ∑ v : V, T.degree v = ∑ v ∈ L, T.degree v + ∑ v ∈ I, T.degree v := by
      rw [← Finset.sum_union hdisj, hunion]
    omega
  have hsum_I_lb : 2 * #I ≤ ∑ v ∈ I, T.degree v := by
    calc 2 * #I = ∑ _v ∈ I, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ I, T.degree v :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hL_ge_two : 2 ≤ #L := by omega
  have hL_ne_two : #L ≠ 2 := by
    intro hL2
    have hsum_I_eq : ∑ v ∈ I, T.degree v = ∑ _v ∈ I, 2 := by
      simp only [Finset.sum_const, smul_eq_mul]
      omega
    have hI_le_two : ∀ v ∈ I, T.degree v ≤ 2 := fun v hv ↦ by
      have hge : ∀ x ∈ I, 2 ≤ T.degree x := fun x hx ↦ (Finset.mem_filter.mp hx).2
      have heq := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_I_eq.symm v hv
      omega
    have hdeg2 : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
      by_cases hv : v ∈ I
      · exact hI_le_two v hv
      · have hvL : v ∈ L := by
          have : v ∈ L ∪ I := hunion ▸ Finset.mem_univ v
          exact (Finset.mem_union.mp this).resolve_right hv
        have := (Finset.mem_filter.mp hvL).2
        omega
    obtain ⟨iso⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
    rw [hcard] at iso
    exact hnotP ⟨iso⟩
  have hL_ge_three : 3 ≤ #L := by omega
  have hI_ge_two : 2 ≤ #I := by
    by_contra! hI_le_one
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hI_le_one) with hI0 | hI1
    · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
      rw [hI_empty, Finset.sum_empty] at hsum_split
      omega
    · obtain ⟨c, hcI⟩ := Finset.card_eq_one.mp hI1
      have hcdeg : T.degree c = n - 1 := by
        rw [hcI, Finset.sum_singleton] at hsum_split
        omega
      have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun w hw ↦
        Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset c w).mp hw)).symm,
          Finset.mem_univ w⟩
      have hcard_nb : #(Finset.univ.erase c) ≤ #(T.neighborFinset c) := by
        rw [T.card_neighborFinset_eq_degree, hcdeg, Finset.card_erase_of_mem (Finset.mem_univ c),
          Finset.card_univ, hcard]
      have hnb_eq : T.neighborFinset c = Finset.univ.erase c :=
        Finset.eq_of_subset_of_card_le hsub hcard_nb
      have huniv : T.IsUniversal c := fun w hcw ↦ by
        rw [← T.mem_neighborFinset, hnb_eq]
        exact Finset.mem_erase.mpr ⟨hcw.symm, Finset.mem_univ w⟩
      have hTstar : T = starGraph c :=
        eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three
      obtain ⟨iso⟩ := iso_starGraph_zero_of_card_eq (by omega) hcard c
      exact hnotS ⟨(Iso.refl (G := T)).trans (by subst hTstar; exact iso)⟩
  have hex_ge_three : ∃ v₀ ∈ I, 3 ≤ T.degree v₀ := by
    by_contra! hle2
    have hsum_le : ∑ v ∈ I, T.degree v ≤ 2 * #I := by
      calc ∑ v ∈ I, T.degree v
          ≤ ∑ _v ∈ I, 2 := Finset.sum_le_sum fun v hv ↦ Nat.le_of_lt_succ (hle2 v hv)
        _ = 2 * #I := by simp [mul_comm]
    omega
  obtain ⟨v₀, hv₀I, hv₀deg⟩ := hex_ge_three
  have hL_nonempty : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ℓ₀, hℓ₀L⟩ := hL_nonempty
  have hℓ₀deg : T.degree ℓ₀ = 1 := (Finset.mem_filter.mp hℓ₀L).2
  have hdiff2 : (2 : ℝ) ≤ |(T.degree v₀ : ℝ) - (T.degree ℓ₀ : ℝ)| := by
    have hv₀R : (3 : ℝ) ≤ T.degree v₀ := Nat.cast_le.mpr hv₀deg
    rw [hℓ₀deg, Nat.cast_one, abs_of_nonneg (by linarith)]
    linarith
  have hlt_pairs := card_distinct_degree_pairs_lt_sigmaTotalPowerIrregularity T hp hdiff2
  have hprod_le_pairs : #L * #I ≤
      #((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ decide (T.degree a ≠ T.degree b),
          fun _ _ ↦ by simp [ne_comm]⟩ e = true) := by
    rw [card_distinct_pairs_eq_card_diff_lt, ← Finset.card_product]
    refine Finset.card_le_card fun q hq ↦ ?_
    obtain ⟨hqL, hqI⟩ := Finset.mem_product.mp hq
    have h1 := (Finset.mem_filter.mp hqL).2
    have h2 := (Finset.mem_filter.mp hqI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hcardR : (#L : ℝ) + (#I : ℝ) = n := by exact_mod_cast hcardLI
  have hLR : (3 : ℝ) ≤ #L := by exact_mod_cast hL_ge_three
  have hIR : (2 : ℝ) ≤ #I := by exact_mod_cast hI_ge_two
  have hmul_lbR : 2 * ((n : ℝ) - 2) ≤ (#L * #I : ℕ) := by
    rw [Nat.cast_mul]
    nlinarith
  have hpairsR : ((#L * #I : ℕ) : ℝ) ≤
      (#((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ decide (T.degree a ≠ T.degree b),
          fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) := Nat.cast_le.mpr hprod_le_pairs
  rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by omega) hp]
  linarith

/-- Any `n`-vertex tree (`4 ≤ n`, `p > 0`) with $\sigma_t^p(T) \le \sigma_t^p(P_n)$ is
isomorphic to `pathGraph n` or `starGraph ⟨0, _⟩`. -/
theorem IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {p : ℝ} (hp : 0 < p)
    (hle : T.sigmaTotalPowerIrregularity p ≤ (pathGraph n).sigmaTotalPowerIrregularity p) :
    Nonempty (T ≃g pathGraph n) ∨ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  by_contra hnot
  rw [not_or] at hnot
  have hlt := IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso
    hcard hn hT hp hnot.1 hnot.2
  linarith

/-- Every `n`-vertex tree (`4 ≤ n`, `p > 0`) satisfies
$\min(\sigma_t^p(P_n), \sigma_t^p(S_n)) \le \sigma_t^p(T)$. -/
theorem IsTree.min_pathGraph_starGraph_le {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 4 ≤ n) (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {p : ℝ} (hp : 0 < p) :
    min ((pathGraph n).sigmaTotalPowerIrregularity p)
        ((starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p) ≤
      T.sigmaTotalPowerIrregularity p := by
  by_cases hP : Nonempty (T ≃g pathGraph n)
  · obtain ⟨e⟩ := hP
    rw [e.sigmaTotalPowerIrregularity_eq p]
    exact min_le_left _ _
  · by_cases hS : Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n))
    · obtain ⟨e⟩ := hS
      rw [e.sigmaTotalPowerIrregularity_eq p]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans
        (IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso hcard hn hT hp hP hS).le

end TreeLowerBound

/-! ### 3. Trees Minimizing $\sigma_t^p$-Irregularity -/

section MinTree

private lemma min_le_pathGraph_and_starGraph {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 4 ≤ n) {p : ℝ}
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hmin : ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj], T'.IsTree →
      T.sigmaTotalPowerIrregularity p ≤ T'.sigmaTotalPowerIrregularity p) :
    T.sigmaTotalPowerIrregularity p ≤ (pathGraph n).sigmaTotalPowerIrregularity p ∧
      T.sigmaTotalPowerIrregularity p ≤
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let T_P : SimpleGraph V := (pathGraph n).comap e
  let T_S : SimpleGraph V := (starGraph (⟨0, by omega⟩ : Fin n)).comap e
  have hTP_tree : T_P.IsTree := isTree_comap_equiv e (isTree_pathGraph.mpr (by omega))
  have hTS_tree : T_S.IsTree := isTree_comap_equiv e (isTree_starGraph (⟨0, by omega⟩ : Fin n))
  have hTP_eq : T_P.sigmaTotalPowerIrregularity p = (pathGraph n).sigmaTotalPowerIrregularity p :=
    (Iso.comap e (pathGraph n)).sigmaTotalPowerIrregularity_eq p
  have hTS_eq : T_S.sigmaTotalPowerIrregularity p =
      (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p :=
    (Iso.comap e (starGraph (⟨0, by omega⟩ : Fin n))).sigmaTotalPowerIrregularity_eq p
  exact ⟨hTP_eq ▸ hmin T_P hTP_tree, hTS_eq ▸ hmin T_S hTS_tree⟩

/-- If `treeThreshold n < p` (`4 ≤ n`, `0 < p`), every tree minimizing
`sigmaTotalPowerIrregularity p` among `n`-vertex trees is isomorphic to `pathGraph n`. -/
theorem thm_min_tree_gt {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj], T'.IsTree →
      T.sigmaTotalPowerIrregularity p ≤ T'.sigmaTotalPowerIrregularity p)
    (hgt : treeThreshold n < p) :
    Nonempty (T ≃g pathGraph n) := by
  obtain ⟨hleP, _⟩ := min_le_pathGraph_and_starGraph hcard hn hmin
  rcases IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph hcard hn hT hp hleP with
    hisoP | hS
  · exact hisoP
  · obtain ⟨isoS⟩ := hS
    have hlt := (sigmaTotalPowerIrregularity_pathGraph_lt_starGraph_iff hn hp).mpr hgt
    rw [isoS.sigmaTotalPowerIrregularity_eq p] at hleP
    linarith

/-- If `p = treeThreshold n` (`4 ≤ n`, `0 < p`), every tree minimizing
`sigmaTotalPowerIrregularity p` among `n`-vertex trees is isomorphic to `pathGraph n` or
`starGraph ⟨0, _⟩`. -/
theorem thm_min_tree_eq {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj], T'.IsTree →
      T.sigmaTotalPowerIrregularity p ≤ T'.sigmaTotalPowerIrregularity p)
    (heq : p = treeThreshold n) :
    Nonempty (T ≃g pathGraph n) ∨ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  obtain ⟨_, hleS⟩ := min_le_pathGraph_and_starGraph hcard hn hmin
  have hPS := (sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff hn hp).mpr heq
  exact IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph hcard hn hT hp
    (hleS.trans hPS.ge)

/-- If `p < treeThreshold n` (`4 ≤ n`, `0 < p`), every tree minimizing
`sigmaTotalPowerIrregularity p` among `n`-vertex trees is isomorphic to `starGraph ⟨0, _⟩`. -/
theorem thm_min_tree_lt {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj], T'.IsTree →
      T.sigmaTotalPowerIrregularity p ≤ T'.sigmaTotalPowerIrregularity p)
    (hlt : p < treeThreshold n) :
    Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  obtain ⟨_, hleS⟩ := min_le_pathGraph_and_starGraph hcard hn hmin
  have hSP := (sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff hn hp).mpr hlt
  have hleP : T.sigmaTotalPowerIrregularity p ≤ (pathGraph n).sigmaTotalPowerIrregularity p :=
    hleS.trans hSP.le
  rcases IsTree.nonempty_iso_starGraph_or_pathGraph_of_le_pathGraph hcard hn hT hp hleP with
    hP | hisoS
  · obtain ⟨isoP⟩ := hP
    rw [isoP.sigmaTotalPowerIrregularity_eq p] at hleS
    linarith
  · exact hisoS

/-- If `0 < p < treeThreshold n` (`4 ≤ n`), `starGraph ⟨0, _⟩` strictly minimizes
`sigmaTotalPowerIrregularity p` and `pathGraph n` attains the strict second smallest value among
all `n`-vertex trees. -/
theorem thm_min_tree_second_min {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) (hlt : p < treeThreshold n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p <
        (pathGraph n).sigmaTotalPowerIrregularity p ∧
      ∀ (T' : SimpleGraph V) [DecidableRel T'.Adj], T'.IsTree →
        ¬ Nonempty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n)) →
        ¬ Nonempty (T' ≃g pathGraph n) →
        (pathGraph n).sigmaTotalPowerIrregularity p < T'.sigmaTotalPowerIrregularity p :=
  ⟨(sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff hn hp).mpr hlt,
    fun _ _ hT' hnotS hnotP ↦
      IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso
        hcard hn hT' hp hnotP hnotS⟩

/-- Existence/non-vacuity of path minimizers: for `4 ≤ n` and `treeThreshold n ≤ p`, `pathGraph n`
minimizes `sigmaTotalPowerIrregularity p` among all trees on `Fin n`. -/
theorem isMin_pathGraph_of_treeThreshold_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hle : treeThreshold n ≤ p) :
    (pathGraph n).IsTree ∧
      ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj], T'.IsTree →
        (pathGraph n).sigmaTotalPowerIrregularity p ≤ T'.sigmaTotalPowerIrregularity p := by
  have hp : 0 < p := lt_of_lt_of_le (treeThreshold_pos hn) hle
  refine ⟨isTree_pathGraph.mpr (by omega), fun T' _ hT' ↦ ?_⟩
  have hmin := IsTree.min_pathGraph_starGraph_le (Fintype.card_fin n) hn T' hT' hp
  have hPS : (pathGraph n).sigmaTotalPowerIrregularity p ≤
      (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ((sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff hn hp).mpr heq.symm).le
    · exact ((sigmaTotalPowerIrregularity_pathGraph_lt_starGraph_iff hn hp).mpr hlt).le
  exact (le_min le_rfl hPS).trans hmin

/-- Existence/non-vacuity of star minimizers: for `4 ≤ n` and `0 < p ≤ treeThreshold n`,
`starGraph ⟨0, _⟩` minimizes `sigmaTotalPowerIrregularity p` among all trees on `Fin n`. -/
theorem isMin_starGraph_of_le_treeThreshold {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : 0 < p) (hle : p ≤ treeThreshold n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).IsTree ∧
      ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj], T'.IsTree →
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p ≤
          T'.sigmaTotalPowerIrregularity p := by
  refine ⟨isTree_starGraph (⟨0, by omega⟩ : Fin n), fun T' _ hT' ↦ ?_⟩
  have hmin := IsTree.min_pathGraph_starGraph_le (Fintype.card_fin n) hn T' hT' hp
  have hSP : (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p ≤
      (pathGraph n).sigmaTotalPowerIrregularity p := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ((sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff hn hp).mpr heq).symm.le
    · exact ((sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff hn hp).mpr hlt).le
  exact (le_min hSP le_rfl).trans hmin

end MinTree

/-! ### 4. Prose Remark Counterexample ($f(n) = 1/n$) and Sharp Repair ($p \ge 1$) -/

section RemarkCounterexample

/-- For every `n ≥ 5`, `1 / (n : ℝ)` lies strictly below `treeThreshold n`. -/
theorem one_div_lt_treeThreshold {n : ℕ} (hn : 5 ≤ n) :
    (1 / (n : ℝ)) < treeThreshold n := by
  have hnR : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hb : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hxpos : 0 < (2 * (n : ℝ) - 4) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [treeThreshold_def, Real.lt_logb_iff_rpow_lt hb hxpos]
  have hpow : ((n : ℝ) - 2) < ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1)) ^ n := by
    calc (n : ℝ) - 2 < (3 / 2 : ℝ) ^ n := sub_two_lt_three_div_two_pow hn
      _ ≤ ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1)) ^ n :=
          pow_le_pow_left₀ (by norm_num) (three_div_two_le_threshold_arg hn) n
  have hcancel : (((n : ℝ) - 2) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) - 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel (by positivity),
      Real.rpow_one]
  by_contra! hle
  have hpow_le := pow_le_pow_left₀ hxpos.le hle n
  rw [hcancel] at hpow_le
  linarith

/-- For every `n ≥ 5`, `(starGraph ⟨0, _⟩).sigmaTotalPowerIrregularity (1 / n)` is strictly
smaller than `(subdividedClawFin n).sigmaTotalPowerIrregularity (1 / n)`. -/
theorem starGraph_lt_subdividedClawFin_one_div {n : ℕ} (hn : 5 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity (1 / (n : ℝ)) <
      (subdividedClawFin n).sigmaTotalPowerIrregularity (1 / (n : ℝ)) := by
  have hnR : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  rw [sigmaTotalPowerIrregularity_starGraph_center _ (by simp; omega) hp,
    sigmaTotalPowerIrregularity_subdividedClawFin (by omega) hp]
  simp only [Fintype.card_fin]
  have hrpow_lt : ((n : ℝ) - 2) ^ (1 / (n : ℝ)) < (7 / 4 : ℝ) := by
    by_contra! hle
    have hpow_le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 4) hle n
    have hcancel : (((n : ℝ) - 2) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) - 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel (by positivity),
        Real.rpow_one]
    rw [hcancel] at hpow_le
    linarith [sub_two_lt_seven_div_four_pow hn]
  have hfrac : (7 / 4 : ℝ) ≤ (4 * (n : ℝ) - 13) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hstar_lt : ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ (1 / (n : ℝ)) < 4 * (n : ℝ) - 13 := by
    calc ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ (1 / (n : ℝ))
        < ((n : ℝ) - 1) * (7 / 4 : ℝ) := by gcongr; linarith
      _ ≤ ((n : ℝ) - 1) * ((4 * (n : ℝ) - 13) / ((n : ℝ) - 1)) := by gcongr; linarith
      _ = 4 * (n : ℝ) - 13 := mul_div_cancel₀ _ (by linarith)
  have htwo : (1 : ℝ) < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.one_lt_rpow (by norm_num) (by positivity)
  linarith

/-- Concrete `n = 5` counterexample to the prose remark for `f(n) = 1 / n`: both
`1 / 5 < treeThreshold 5` and
`(starGraph (0 : Fin 5)).sigmaTotalPowerIrregularity (1 / 5)` is strictly less than
`(subdividedClawFin 5).sigmaTotalPowerIrregularity (1 / 5)`. -/
theorem remark_one_over_n_counterexample :
    (1 / 5 : ℝ) < treeThreshold 5 ∧
      (starGraph (0 : Fin 5)).sigmaTotalPowerIrregularity (1 / 5) <
        (subdividedClawFin 5).sigmaTotalPowerIrregularity (1 / 5) := by
  have h1 := one_div_lt_treeThreshold (n := 5) (by decide)
  have h2 := starGraph_lt_subdividedClawFin_one_div (n := 5) (by decide)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Sharp repair of the prose remark: for all `n ≥ 5` and `1 ≤ p`, `treeThreshold n < p` and
`(subdividedClawFin n).sigmaTotalPowerIrregularity p` is strictly less than
`(starGraph ⟨0, _⟩).sigmaTotalPowerIrregularity p`. -/
theorem subdividedClawFin_lt_starGraph_of_one_le {n : ℕ} (hn : 5 ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    treeThreshold n < p ∧
      (subdividedClawFin n).sigmaTotalPowerIrregularity p <
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity p := by
  refine ⟨(treeThreshold_lt_one (by omega)).trans_le hp, ?_⟩
  have hnR : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hppos : 0 < p := by linarith
  rw [sigmaTotalPowerIrregularity_subdividedClawFin (by omega) hppos,
    sigmaTotalPowerIrregularity_starGraph_center _ (by simp; omega) hppos]
  simp only [Fintype.card_fin]
  set x : ℝ := (n : ℝ) - 2
  have hx3 : 3 ≤ x := by dsimp [x]; linarith
  have hxpos : 0 < x := by linarith
  have hratio_le : (2 / x) ^ p ≤ 2 / 3 := by
    have hle1 : (2 / x) ^ p ≤ (2 / x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one hxpos]; linarith) hp
    have h2x : (2 / x) ^ (1 : ℝ) ≤ 2 / 3 := by
      rw [Real.rpow_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx3
    exact hle1.trans h2x
  have htwo_le : (2 : ℝ) ^ p ≤ (2 / 3) * x ^ p := by
    have hx_rpow_nonneg : 0 ≤ x ^ p := Real.rpow_nonneg hxpos.le p
    calc (2 : ℝ) ^ p = (2 / x * x) ^ p := by rw [div_mul_cancel₀ _ hxpos.ne']
      _ = (2 / x) ^ p * x ^ p := Real.mul_rpow (by positivity) hxpos.le
      _ ≤ (2 / 3) * x ^ p := mul_le_mul_of_nonneg_right hratio_le hx_rpow_nonneg
  have hx_le_rpow : x ≤ x ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hp
  have hquad : 4 * (x - 2) < (x - 1) * x := by nlinarith [sq_nonneg (x - 3)]
  have hrem : (x - 1) * x ≤ (x - 1) * x ^ p :=
    mul_le_mul_of_nonneg_left hx_le_rpow (by linarith)
  have hsub : 4 * (n : ℝ) - 16 = 4 * (x - 2) := by dsimp [x]; ring
  have hstar : ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ p = (x - 1) * x ^ p + 2 * x ^ p := by
    dsimp [x]; ring
  linarith

/-- Specialization of `subdividedClawFin_lt_starGraph_of_one_le` to `p = 1`: for every `n ≥ 5`,
`treeThreshold n < 1` and `(subdividedClawFin n).sigmaTotalPowerIrregularity 1` is strictly less
than `(starGraph ⟨0, _⟩).sigmaTotalPowerIrregularity 1`. -/
theorem subdividedClawFin_lt_starGraph_one {n : ℕ} (hn : 5 ≤ n) :
    treeThreshold n < 1 ∧
      (subdividedClawFin n).sigmaTotalPowerIrregularity 1 <
        (starGraph (⟨0, by omega⟩ : Fin n)).sigmaTotalPowerIrregularity 1 :=
  subdividedClawFin_lt_starGraph_of_one_le hn le_rfl

/-- For `5 ≤ n`, `subdividedClawFin n` is not isomorphic to `pathGraph n`. -/
theorem not_nonempty_iso_subdividedClawFin_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ Nonempty (subdividedClawFin n ≃g pathGraph n) := by
  rintro ⟨e⟩
  have hdeg := e.degree_eq ⟨0, by omega⟩
  rw [degree_subdividedClawFin_zero (by omega)] at hdeg
  have hle := degree_pathGraph_le_two n (e ⟨0, by omega⟩)
  omega

/-- For `5 ≤ n`, `subdividedClawFin n` is not isomorphic to `starGraph ⟨0, _⟩`. -/
theorem not_nonempty_iso_subdividedClawFin_starGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ Nonempty (subdividedClawFin n ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  rintro ⟨e⟩
  have hdeg := e.degree_eq ⟨3, by omega⟩
  rw [degree_subdividedClawFin_interior (n := n) (u := ⟨3, by omega⟩) (by simp) (by simp; omega)]
    at hdeg
  by_cases hc : e ⟨3, by omega⟩ = ⟨0, by omega⟩
  · rw [hc, degree_starGraph_center, Fintype.card_fin] at hdeg
    omega
  · rw [degree_starGraph_of_ne_center hc] at hdeg
    omega

end RemarkCounterexample

/-! ### 5. Open Problem on Maximum-Irregularity Trees -/

section OpenProblem

/-- Open problem on trees maximizing $\sigma_t^{f(n)}$: given a positive function `f : ℕ → ℝ`
tending to `0` as `n → ∞`, `ProblemMaxTree f Tmax` asserts that for every `n ≥ 4`, `Tmax n hn` is
a tree maximizing `sigmaTotalPowerIrregularity (f n)` among all trees on `Fin n`. -/
def ProblemMaxTree (f : ℕ → ℝ) (Tmax : ∀ n : ℕ, 4 ≤ n → SimpleGraph (Fin n)) : Prop :=
  (∀ n, 4 ≤ n → 0 < f n) → Filter.Tendsto f Filter.atTop (nhds 0) →
    ∀ n (hn : 4 ≤ n),
      let _ := Classical.decRel (Tmax n hn).Adj
      (Tmax n hn).IsTree ∧
        ∀ T : SimpleGraph (Fin n), [DecidableRel T.Adj] → T.IsTree →
          T.sigmaTotalPowerIrregularity (f n) ≤ (Tmax n hn).sigmaTotalPowerIrregularity (f n)

/-- Definitional unfolding of `ProblemMaxTree`. -/
theorem ProblemMaxTree_def (f : ℕ → ℝ) (Tmax : ∀ n : ℕ, 4 ≤ n → SimpleGraph (Fin n)) :
    ProblemMaxTree f Tmax ↔
      ((∀ n, 4 ≤ n → 0 < f n) → Filter.Tendsto f Filter.atTop (nhds 0) →
        ∀ n (hn : 4 ≤ n),
          let _ := Classical.decRel (Tmax n hn).Adj
          (Tmax n hn).IsTree ∧
            ∀ T : SimpleGraph (Fin n), [DecidableRel T.Adj] → T.IsTree →
              T.sigmaTotalPowerIrregularity (f n) ≤
                (Tmax n hn).sigmaTotalPowerIrregularity (f n)) := Iff.rfl

/-- Equivalence eliminating the classical `DecidableRel` instance in `ProblemMaxTree` when a
decidable adjacency instance is available for each `Tmax n hn`. -/
theorem ProblemMaxTree_iff (f : ℕ → ℝ) (Tmax : ∀ n : ℕ, 4 ≤ n → SimpleGraph (Fin n))
    [∀ n (hn : 4 ≤ n), DecidableRel (Tmax n hn).Adj] :
    ProblemMaxTree f Tmax ↔
      ((∀ n, 4 ≤ n → 0 < f n) → Filter.Tendsto f Filter.atTop (nhds 0) →
        ∀ n (hn : 4 ≤ n),
          (Tmax n hn).IsTree ∧
            ∀ T : SimpleGraph (Fin n), [DecidableRel T.Adj] → T.IsTree →
              T.sigmaTotalPowerIrregularity (f n) ≤
                (Tmax n hn).sigmaTotalPowerIrregularity (f n)) := by
  rw [ProblemMaxTree_def]
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun n hn ↦ and_congr Iff.rfl ?_
  refine forall₃_congr fun T _ _ ↦ ?_
  rw [sigmaTotalPowerIrregularity_congr_decidable (f n) (Tmax n hn)
    (Classical.decRel (Tmax n hn).Adj) inferInstance]

/-- Non-vacuity of `ProblemMaxTree`: for every `f : ℕ → ℝ`, finiteness of the set of trees on
`Fin n` guarantees the existence of an extremal family `Tmax` satisfying `ProblemMaxTree f Tmax`.
-/
theorem exists_problemMaxTree (f : ℕ → ℝ) : ∃ Tmax, ProblemMaxTree f Tmax := by
  classical
  have hex : ∀ n (hn : 4 ≤ n), ∃ M : SimpleGraph (Fin n),
      M.IsTree ∧ ∀ T : SimpleGraph (Fin n), [DecidableRel T.Adj] → T.IsTree →
        T.sigmaTotalPowerIrregularity (f n) ≤ M.sigmaTotalPowerIrregularity (f n) := by
    intro n hn
    have : Finite (SimpleGraph (Fin n)) :=
      Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
    let Sfin : Finset (SimpleGraph (Fin n)) :=
      (Set.toFinite {T : SimpleGraph (Fin n) | T.IsTree}).toFinset
    have hSne : Sfin.Nonempty := ⟨pathGraph n, (Set.Finite.mem_toFinset _).mpr
      (isTree_pathGraph.mpr (by omega))⟩
    obtain ⟨M, hM, hmax⟩ := Sfin.exists_max_image
      (fun T ↦ T.sigmaTotalPowerIrregularity (f n)) hSne
    refine ⟨M, (Set.Finite.mem_toFinset _).mp hM, fun T instT hT ↦ ?_⟩
    rw [sigmaTotalPowerIrregularity_congr_decidable (f n) T instT _]
    exact hmax T ((Set.Finite.mem_toFinset _).mpr hT)
  refine ⟨fun n hn ↦ Classical.choose (hex n hn), fun _ _ n hn ↦ ?_⟩
  obtain ⟨hM, hmax⟩ := Classical.choose_spec (hex n hn)
  refine ⟨hM, fun T instT hT ↦ ?_⟩
  rw [sigmaTotalPowerIrregularity_congr_decidable (f n) (Classical.choose (hex n hn)) _ _]
  exact hmax T hT

end OpenProblem

/-! ### 6. Concrete `[Nontrivial]` Witnesses at $n = 4$ and $n = 5$ -/

section Witnesses

/-- At `n = 4` and `p = 1`: `treeThreshold 4 < 1`, `pathGraph 4` has $\sigma_t^1 = 4 < 6$,
and `pathGraph 4` attains the minimum among all trees on `Fin 4`. -/
theorem witness_fin_four_gt :
    treeThreshold 4 < 1 ∧
      (pathGraph 4).sigmaTotalPowerIrregularity 1 = 4 ∧
      (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity 1 = 6 ∧
      (pathGraph 4).IsTree ∧
      ∀ (T : SimpleGraph (Fin 4)) [DecidableRel T.Adj], T.IsTree →
        (pathGraph 4).sigmaTotalPowerIrregularity 1 ≤ T.sigmaTotalPowerIrregularity 1 := by
  have hlt : treeThreshold 4 < 1 := treeThreshold_lt_one (by decide)
  have hP : (pathGraph 4).sigmaTotalPowerIrregularity 1 = 4 := by
    rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by decide) one_pos]; norm_num
  have hS : (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity 1 = 6 := by
    rw [sigmaTotalPowerIrregularity_starGraph (by decide) one_pos]; norm_num
  obtain ⟨hT, hmin⟩ := isMin_pathGraph_of_treeThreshold_le (n := 4) (by decide) hlt.le
  exact ⟨hlt, hP, hS, hT, hmin⟩

/-- At `n = 4` and `p = 1 / 4`: `1 / 4 < treeThreshold 4`, `starGraph (0 : Fin 4)` has strictly
smaller $\sigma_t^{1/4}$ than `pathGraph 4`, and `starGraph (0 : Fin 4)` attains the minimum among
all trees on `Fin 4`. -/
theorem witness_fin_four_lt :
    (1 / 4 : ℝ) < treeThreshold 4 ∧
      (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity (1 / 4) <
        (pathGraph 4).sigmaTotalPowerIrregularity (1 / 4) ∧
      (starGraph (0 : Fin 4)).IsTree ∧
      ∀ (T : SimpleGraph (Fin 4)) [DecidableRel T.Adj], T.IsTree →
        (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity (1 / 4) ≤
          T.sigmaTotalPowerIrregularity (1 / 4) := by
  have hlt : (1 / 4 : ℝ) < treeThreshold 4 := by
    rw [treeThreshold_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have hpow : (((2 : ℝ) ^ (1 / 4 : ℝ))) ^ 4 < ((2 * (4 : ℝ) - 4) / ((4 : ℝ) - 1)) ^ 4 := by
      have hcancel : (((2 : ℝ) ^ (1 / 4 : ℝ))) ^ 4 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [hcancel]
      norm_num
    by_contra! hle
    have hpow_le := pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hSP := (sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff
    (n := 4) (by decide) (by norm_num)).mpr hlt
  obtain ⟨hT, hmin⟩ := isMin_starGraph_of_le_treeThreshold (n := 4) (by decide) (by norm_num) hlt.le
  exact ⟨hlt, hSP, hT, hmin⟩

/-- At `n = 4` and `p = treeThreshold 4`: `pathGraph 4` and `starGraph (0 : Fin 4)` are
non-isomorphic trees with equal minimal value `4`. -/
theorem witness_fin_four_eq :
    ¬ Nonempty (pathGraph 4 ≃g starGraph (0 : Fin 4)) ∧
      (pathGraph 4).sigmaTotalPowerIrregularity (treeThreshold 4) = 4 ∧
      (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity (treeThreshold 4) = 4 := by
  have hp : 0 < treeThreshold 4 := treeThreshold_pos (by decide)
  have hP : (pathGraph 4).sigmaTotalPowerIrregularity (treeThreshold 4) = 4 := by
    rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by decide) hp]; norm_num
  have hS : (starGraph (0 : Fin 4)).sigmaTotalPowerIrregularity (treeThreshold 4) = 4 :=
    ((sigmaTotalPowerIrregularity_pathGraph_eq_starGraph_iff
      (n := 4) (by decide) hp).mpr rfl).symm.trans hP
  exact ⟨not_nonempty_iso_pathGraph_starGraph (n := 4) (by decide), hP, hS⟩

/-- At `n = 5` and `p = 1 / 5`: `subdividedClawFin 5` is a tree distinct from `pathGraph 5` and
`starGraph (0 : Fin 5)`, and satisfies
$\sigma_t^{1/5}(S_5) < \sigma_t^{1/5}(P_5) < \sigma_t^{1/5}(Y_5)$. -/
theorem witness_fin_five_one_fifth :
    (subdividedClawFin 5).IsTree ∧
      ¬ Nonempty (subdividedClawFin 5 ≃g pathGraph 5) ∧
      ¬ Nonempty (subdividedClawFin 5 ≃g starGraph (0 : Fin 5)) ∧
      (starGraph (0 : Fin 5)).sigmaTotalPowerIrregularity (1 / 5) <
        (pathGraph 5).sigmaTotalPowerIrregularity (1 / 5) ∧
      (pathGraph 5).sigmaTotalPowerIrregularity (1 / 5) <
        (subdividedClawFin 5).sigmaTotalPowerIrregularity (1 / 5) := by
  have hT := isTree_subdividedClawFin (n := 5) (by decide)
  have hnotP := not_nonempty_iso_subdividedClawFin_pathGraph (n := 5) (by decide)
  have hnotS := not_nonempty_iso_subdividedClawFin_starGraph (n := 5) (by decide)
  have hlt : (1 / 5 : ℝ) < treeThreshold 5 := by
    have h := one_div_lt_treeThreshold (n := 5) (by decide)
    norm_num at h
    exact h
  have hSP := (sigmaTotalPowerIrregularity_starGraph_lt_pathGraph_iff
    (n := 5) (by decide) (by norm_num)).mpr hlt
  have hPY := IsTree.pathGraph_sigmaTotalPowerIrregularity_lt_of_not_iso
    (Fintype.card_fin 5) (by decide) hT (p := 1 / 5) (by norm_num) hnotP hnotS
  exact ⟨hT, hnotP, hnotS, hSP, hPY⟩

/-- At `n = 5` and `p = 1`: $\sigma_t^1(P_5) = 6 < \sigma_t^1(Y_5) = 10 < \sigma_t^1(S_5) = 12$. -/
theorem witness_fin_five_one :
    (pathGraph 5).sigmaTotalPowerIrregularity 1 = 6 ∧
      (subdividedClawFin 5).sigmaTotalPowerIrregularity 1 = 10 ∧
      (starGraph (0 : Fin 5)).sigmaTotalPowerIrregularity 1 = 12 := by
  have hP : (pathGraph 5).sigmaTotalPowerIrregularity 1 = 6 := by
    rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by decide) one_pos]; norm_num
  have hY : (subdividedClawFin 5).sigmaTotalPowerIrregularity 1 = 10 :=
    sigmaTotalPowerIrregularity_subdividedClawFin_five_one
  have hS : (starGraph (0 : Fin 5)).sigmaTotalPowerIrregularity 1 = 12 := by
    rw [sigmaTotalPowerIrregularity_starGraph (by decide) one_pos]; norm_num
  exact ⟨hP, hY, hS⟩

end Witnesses

end Papers.arxiv_2411_01530
