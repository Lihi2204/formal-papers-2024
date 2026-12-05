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

public import PaperLib.Combinatorics.SimpleGraph.Antiregular
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Extremizing Antiregular Graphs by Modifying Total $\sigma$-Irregularity: General Graphs

Formalization under standard Lean axioms of Section 1 (Introduction and preliminaries),
Section 2.1 (General graphs), and the exponent comparison and open problems of:
Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov,
*"Extremizing antiregular graphs by modifying total $\sigma$-irregularity"*,
`arXiv:2411.01530` (`irreg-revision.tex`).

## Main declarations

* **Section 1 (Preliminaries, cited identities, and same-degree-sequence witnesses)**:
  * `sigmaTotalPowerIrregularity_pos_iff_not_isRegular`: positivity characterization for `0 < p`.
  * `sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub_four_mul_sq`:
    $\sigma_t(G) = |V| M_1(G) - 4 |E(G)|^2$ unconditionally on all finite simple graphs.
  * `erdos_gallai_modified_n_eq_one_counterexample`, `erdos_gallai_modified_of_two_le`,
    `erdos_gallai_modified_of_one_le`: counterexample at $n = 1$ for the modified prefix range
    $1 \le k \le n - 1$, together with the sharp $n \ge 2$ and full $n \ge 1$ characterizations.
  * `sameDegTree₁`, `sameDegTree₂`, `isTree_sameDegTree₁`, `isTree_sameDegTree₂`,
    `same_deg_seq_distinct_sigmaIrregularity_witness`: explicit 7-vertex non-isomorphic trees
    sharing degree counts $(3, 3, 1)$ on degrees $(1, 2, 3)$, $\sigma_t = 24$, and
    $\mathrm{irr}_t = 18$, yet having $\sigma(T_1) = 10 \neq 8 = \sigma(T_2)$ and
    $\mathrm{irr}(T_1) = \mathrm{irr}(T_2) = 6$.
  * `albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts`: universal proof that
    every 7-vertex graph with degree counts $(3, 3, 1)$ on $(1, 2, 3)$ satisfies
    $\mathrm{irr}(G) \le 9$ and $\mathrm{irr}_t(G) = 18$.
* **Pair-counting API**:
  * `cast_choose_two_sub`, `pairPowerDeviation_le_sub_two_mul_rpow_of_card_image_le`.
* **Section 2.1 (General graphs)**:
  * `thm_gr_trivial_two`, `thm_gr_trivial_three`: trivial cases $n = 2$ (every graph is regular
    and antiregular with $\sigma_t^p = 0$) and $n = 3$ (antiregular graphs attain $\sigma_t^p = 2$
    and regular graphs attain $0$, so antiregular graphs maximize $\sigma_t^p$ for all $p > 0$).
  * `thm_gr_bin`: for $n \ge 4$ and
    $0 < p \le \log_{n-2}\!\left(\frac{n^2 - n - 2}{n^2 - n - 4}\right)$, $\sigma_t^p$ is
    maximized over all simple graphs on $V$ ($|V| = n$) if and only if $G$ is antiregular.
  * `thm_gr_bin_witness_fin_four`: concrete `Fin 4` witness comparing `antiregularGraph 4` against
    `pathGraph 4` at $p = \log_2(5/4)$.
* **Exponent comparison, asymptotic remark, and open problems**:
  * `sub_one_div_sub_two_lt_rpow_one_div` and `logb_sub_one_lt_inv`:
    $\frac{n-1}{n-2} < (n-2)^{1/n}$ and $\log_{n-2}\!\left(\frac{n-1}{n-2}\right) < \frac{1}{n}$
    for $n \ge 6$.
  * `rpow_one_div_sub_two_lt_two`, `not_tendsto_atTop_rpow_one_div_sub_two`,
    `tendsto_rpow_one_div_sub_two`, `tendsto_rpow_logb_sub_one`: refutation of the asymptotic claim
    $\lim_{n\to\infty}(n-2)^{1/n} = \infty$ and proof that both bases raised to their respective
    exponents converge to $1$.
  * `ProblemOneOverN`, `ProblemConstC`, `ProblemConstCAll` (with `_def`/`_iff` lemmas), and
    `problemOneOverN_fin_four`.

## Source correspondence

Corresponds to `irreg-revision.tex`:
* Lines 78–83 (irregularity positivity): `sigmaTotalPowerIrregularity_pos_iff_not_isRegular`.
* Lines 143–149:
  `erdos_gallai_modified_n_eq_one_counterexample`, `erdos_gallai_modified_of_two_le`,
  `erdos_gallai_modified_of_one_le`.
* Lines 155–169: `sameDegTree₁`, `sameDegTree₂`, `isTree_sameDegTree₁`,
  `isTree_sameDegTree₂`, `same_deg_seq_distinct_sigmaIrregularity_witness`,
  `albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts`.
* Lines 178–182 ($\sigma_t(G) = n M_1(G) - 4 m^2$):
  `sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub_four_mul_sq`.
* Line 210 (trivial $n \le 3$ cases): `thm_gr_trivial_two`, `thm_gr_trivial_three`.
* Lines 224–250: `pairPowerDeviation_le_sub_two_mul_rpow_of_card_image_le`,
  `thm_gr_bin`, `thm_gr_bin_witness_fin_four`.
* Lines 302–320 (exponent comparison, asymptotic remark):
  `sub_one_div_sub_two_lt_rpow_one_div`, `logb_sub_one_lt_inv`, `rpow_one_div_sub_two_lt_two`,
  `not_tendsto_atTop_rpow_one_div_sub_two`, `tendsto_rpow_one_div_sub_two`,
  `tendsto_rpow_logb_sub_one`, `ProblemOneOverN`, `ProblemConstC`, `ProblemConstCAll`,
  `problemOneOverN_fin_four`.

## Formalization Notes

* `\label{te-erdos-gallai-modified}` (`irreg-revision.tex:143-149`): the theorem asserts the
  Erdős–Gallai equivalence for all $n \ge 1$ using only the prefix range $1 \le k \le n - 1$. At
  $n = 1$, $d = (2)$ is non-increasing with even sum and vacuously satisfies all prefix bounds for
  $1 \le k \le 0$, yet is not graphical (`erdos_gallai_modified_n_eq_one_counterexample`). The
  criterion holds for $n \ge 2$ (`erdos_gallai_modified_of_two_le`) and for all $n \ge 1$ when
  including $k = n$ (`erdos_gallai_modified_of_one_le`).
* Caption of `\label{fig-different}` (`irreg-revision.tex:161-163`): the prose
  (`irreg-revision.tex:155-156`) uses Figure 1 to illustrate two graphs with the same degree
  sequence $(1, 1, 1, 2, 2, 2, 3)$ and distinct $\sigma$-irregularity ($\sigma(T_1) = 10$ and
  $\sigma(T_2) = 8$, realized by `sameDegTree₁` and `sameDegTree₂`), whereas the caption reports
  $\mathrm{irr}(G_1) = 10$, $\mathrm{irr}(G_2) = 8$, and $\mathrm{irr}_t(G_1) = \mathrm{irr}_t(G_2)
  = 22$. For every 7-vertex graph with degree counts $(3, 3, 1)$ on degrees $(1, 2, 3)$, we prove
  $\mathrm{irr}(G) \le 9$ (never $10$; both `sameDegTree₁` and `sameDegTree₂` have
  $\mathrm{irr} = 6$) and $\mathrm{irr}_t(G) = 18$ (never $22$) in
  `albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts`.
* Asymptotic remark (`irreg-revision.tex:312`): the remark claims
  $\lim_{n\to\infty} (n - 2)^{f(n)} = \infty$ when $f(n) = 1/n$. In fact,
  $(n - 2)^{1/n} < 2$ for every $n \ge 3$ (`rpow_one_div_sub_two_lt_two`), so
  $(n - 2)^{1/n} \not\to \infty$ (`not_tendsto_atTop_rpow_one_div_sub_two`) and instead
  $\lim_{n\to\infty} (n - 2)^{1/n} = 1$ (`tendsto_rpow_one_div_sub_two`).
-/

@[expose] public section

namespace Papers.arxiv_2411_01530

open SimpleGraph
open scoped Finset

/-! ### Section 1: Preliminaries and Cited Identities -/

section Preliminaries

/-- For `0 < p`, the total `p`-power `σ`-irregularity of a finite simple graph `G` is strictly
positive if and only if `G` is not regular. -/
theorem sigmaTotalPowerIrregularity_pos_iff_not_isRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    0 < G.sigmaTotalPowerIrregularity p ↔ ¬ G.IsRegular := by
  have hnonneg : 0 ≤ G.sigmaTotalPowerIrregularity p := G.sigmaTotalPowerIrregularity_nonneg p
  have hzero := G.sigmaTotalPowerIrregularity_eq_zero_iff_isRegular hp
  constructor
  · intro hpos hreg
    linarith [hzero.mpr hreg]
  · intro hnot
    exact lt_of_le_of_ne hnonneg fun heq ↦ hnot (hzero.mp heq.symm)

/-- Total `σ`-irregularity identity in terms of vertex count, first Zagreb index, and edge count:
$\sigma_t(G) = |V| M_1(G) - 4 |E(G)|^2$. -/
theorem sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub_four_mul_sq {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · have hzero_V : Fintype.card V = 0 := Fintype.card_eq_zero
    have hzero_E : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with | _ u _ => exact IsEmpty.elim hemp u
    rw [G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, hzero_V, hzero_E]
    simp
  · have hvar : G.sigmaTotalIrregularity =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * G.degreeVariance) := by
      rw [G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance]
      ring
    have hsum_deg : G.averageDegree * (Fintype.card V : ℝ) = ∑ v : V, (G.degree v : ℝ) :=
      G.averageDegree_mul_card_eq_sum_degrees
    have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hvar, G.card_mul_degreeVariance_eq_firstZagrebIndex_sub]
    have hsq : ((Fintype.card V : ℝ) * G.averageDegree) ^ 2 =
        4 * (#G.edgeFinset : ℝ) ^ 2 := by
      rw [mul_comm (Fintype.card V : ℝ) G.averageDegree, hsum_deg, hhand]
      ring
    linarith [show (Fintype.card V : ℝ) *
        (G.firstZagrebIndex - (Fintype.card V : ℝ) * G.averageDegree ^ 2) =
        (Fintype.card V : ℝ) * G.firstZagrebIndex -
          ((Fintype.card V : ℝ) * G.averageDegree) ^ 2 by ring]

/-- Counterexample at `n = 1` to the modified Erdős–Gallai statement using only `1 ≤ k ≤ n - 1`:
the sequence `![2] : Fin 1 → ℕ` is antitone, has even sum, and vacuously satisfies every prefix
inequality for `1 ≤ k ≤ 1 - 1`, yet is not graphical. -/
theorem erdos_gallai_modified_n_eq_one_counterexample :
    Antitone (![2] : Fin 1 → ℕ) ∧
      Even (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 - 1 → IsErdosGallaiPrefix (![2] : Fin 1 → ℕ) k) ∧
      ¬ IsGraphical (![2] : Fin 1 → ℕ) := by
  have hanti : Antitone (![2] : Fin 1 → ℕ) := by
    intro i j _
    fin_cases i
    fin_cases j
    exact le_rfl
  obtain ⟨heven, hpref, _, hnot⟩ := not_isErdosGallai_fin1_two
  exact ⟨hanti, heven, hpref, hnot⟩

/-- Repaired modified Erdős–Gallai criterion for `2 ≤ n`: an antitone sequence `d : Fin n → ℕ` is
graphical if and only if its sum is even and the Erdős–Gallai prefix bound holds for all
`1 ≤ k ≤ n - 1`. -/
theorem erdos_gallai_modified_of_two_le {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hanti : Antitone d) :
    IsGraphical d ↔
      Even (∑ i, d i) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → IsErdosGallaiPrefix d k :=
  (isErdosGallai_iff_isGraphical hanti).symm.trans (isErdosGallai_iff_of_two_le hn hanti)

/-- Full Erdős–Gallai criterion for `1 ≤ n`: an antitone sequence `d : Fin n → ℕ` is graphical if
and only if its sum is even and the Erdős–Gallai prefix bound holds for all `1 ≤ k ≤ n`. -/
theorem erdos_gallai_modified_of_one_le {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hanti : Antitone d) :
    IsGraphical d ↔
      Even (∑ i, d i) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix d k := by
  rw [← isErdosGallai_iff_isGraphical hanti, isErdosGallai_def d]
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨_, heven, _, hpref⟩
    exact ⟨heven, hpref⟩
  · rintro ⟨heven, hpref⟩
    have hk1 := hpref 1 le_rfl hn
    rw [isErdosGallaiPrefix_iff] at hk1
    have hfilt_lt : (Finset.univ.filter fun i : Fin n ↦ i.val < 1) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero]
      omega
    have hfilt_ge : (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val) = Finset.univ.erase 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, Fin.val_zero, and_true]
      exact Nat.one_le_iff_ne_zero
    have hlhs : (∑ i : Fin n with i.val < 1, d i) = d 0 := by
      rw [hfilt_lt, Finset.sum_singleton]
    have hrhs : ∑ i : Fin n with 1 ≤ i.val, min 1 (d i) ≤ n - 1 := by
      calc ∑ i : Fin n with 1 ≤ i.val, min 1 (d i)
          ≤ ∑ _i : Fin n with 1 ≤ _i.val, 1 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = n - 1 := by
              rw [hfilt_ge, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
    have hd0 : d 0 ≤ n - 1 := by omega
    have hlt : ∀ i : Fin n, d i < n := fun i ↦ by
      have hi : d i ≤ d 0 := hanti (Fin.zero_le i)
      omega
    exact ⟨hanti, heven, hlt, hpref⟩

end Preliminaries

/-! ### Section 1: Same-Degree-Sequence Witness and Degree-Count Bounds -/

section SameDegreeSequenceWitness

/-- First `7`-vertex tree with degree sequence `(1, 1, 1, 2, 2, 2, 3)`: vertex `0` adjacent to
`1, 2, 3`, and path `3 - 4 - 5 - 6`. -/
def sameDegTree₁ : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (v.val = 3 ∧ u.val = 4) ∨
    (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
    (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency instance for `sameDegTree₁`. -/
instance instDecidableRelSameDegTree₁ : DecidableRel sameDegTree₁.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
     (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
     (u.val = 3 ∧ v.val = 4) ∨ (v.val = 3 ∧ u.val = 4) ∨
     (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
     (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)))

/-- Definitional unfolding of `sameDegTree₁`. -/
theorem sameDegTree₁_def :
    sameDegTree₁ =
      { Adj := fun u v : Fin 7 ↦
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
          (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
          (u.val = 3 ∧ v.val = 4) ∨ (v.val = 3 ∧ u.val = 4) ∨
          (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
          (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } :=
  rfl

/-- Adjacency characterization of `sameDegTree₁`. -/
@[simp, grind =]
theorem sameDegTree₁_adj {u v : Fin 7} :
    sameDegTree₁.Adj u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (v.val = 3 ∧ u.val = 4) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
      (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6) :=
  Iff.rfl

/-- Second `7`-vertex tree with degree sequence `(1, 1, 1, 2, 2, 2, 3)`: vertex `0` adjacent to
`1, 2, 4`, together with `2 - 3` and `4 - 5 - 6`. -/
def sameDegTree₂ : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 4)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 4)) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (v.val = 2 ∧ u.val = 3) ∨
    (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
    (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency instance for `sameDegTree₂`. -/
instance instDecidableRelSameDegTree₂ : DecidableRel sameDegTree₂.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 4)) ∨
     (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 4)) ∨
     (u.val = 2 ∧ v.val = 3) ∨ (v.val = 2 ∧ u.val = 3) ∨
     (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
     (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)))

/-- Definitional unfolding of `sameDegTree₂`. -/
theorem sameDegTree₂_def :
    sameDegTree₂ =
      { Adj := fun u v : Fin 7 ↦
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 4)) ∨
          (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 4)) ∨
          (u.val = 2 ∧ v.val = 3) ∨ (v.val = 2 ∧ u.val = 3) ∨
          (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
          (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } :=
  rfl

/-- Adjacency characterization of `sameDegTree₂`. -/
@[simp, grind =]
theorem sameDegTree₂_adj {u v : Fin 7} :
    sameDegTree₂.Adj u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 4)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 4)) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (v.val = 2 ∧ u.val = 3) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (v.val = 4 ∧ u.val = 5) ∨
      (u.val = 5 ∧ v.val = 6) ∨ (v.val = 5 ∧ u.val = 6) :=
  Iff.rfl

private lemma two_mul_edgeDegreeSum_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    2 * G.edgeDegreeSum w hw =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) := by
  classical
  let φ : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩
  have hsum_ite : ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) =
      ∑ u : V, ∑ v : V, if G.Adj u v then w (G.degree u) (G.degree v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [mem_neighborFinset]
  have hdart : ∑ u : V, ∑ v : V, (if G.Adj u v then w (G.degree u) (G.degree v) else 0) =
      ∑ d : G.Dart, φ d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, φ d.edge = 2 * ∑ e ∈ G.edgeFinset, φ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum_ite, hdart, hfiber, edgeDegreeSum_def, edgeWeightSum_def]

private lemma sum_univ_fin7 {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ u : Fin 7, f u = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hu]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ac_rfl

/-- `sameDegTree₁` is a tree. -/
theorem isTree_sameDegTree₁ : sameDegTree₁.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hconn : sameDegTree₁.Connected := by
    have h03 : sameDegTree₁.Reachable 0 3 := (by decide : sameDegTree₁.Adj 0 3).reachable
    have h04 : sameDegTree₁.Reachable 0 4 := h03.trans (by decide : sameDegTree₁.Adj 3 4).reachable
    have h05 : sameDegTree₁.Reachable 0 5 := h04.trans (by decide : sameDegTree₁.Adj 4 5).reachable
    have hreach : ∀ v : Fin 7, sameDegTree₁.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl _
      · exact (by decide : sameDegTree₁.Adj 0 1).reachable
      · exact (by decide : sameDegTree₁.Adj 0 2).reachable
      · exact h03
      · exact h04
      · exact h05
      · exact h05.trans (by decide : sameDegTree₁.Adj 5 6).reachable
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := sameDegTree₁.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 7, sameDegTree₁.degree v = 12 := by decide
  omega

/-- `sameDegTree₂` is a tree. -/
theorem isTree_sameDegTree₂ : sameDegTree₂.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hconn : sameDegTree₂.Connected := by
    have h02 : sameDegTree₂.Reachable 0 2 := (by decide : sameDegTree₂.Adj 0 2).reachable
    have h04 : sameDegTree₂.Reachable 0 4 := (by decide : sameDegTree₂.Adj 0 4).reachable
    have h05 : sameDegTree₂.Reachable 0 5 := h04.trans (by decide : sameDegTree₂.Adj 4 5).reachable
    have hreach : ∀ v : Fin 7, sameDegTree₂.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl _
      · exact (by decide : sameDegTree₂.Adj 0 1).reachable
      · exact h02
      · exact h02.trans (by decide : sameDegTree₂.Adj 2 3).reachable
      · exact h04
      · exact h05
      · exact h05.trans (by decide : sameDegTree₂.Adj 5 6).reachable
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := sameDegTree₂.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 7, sameDegTree₂.degree v = 12 := by decide
  omega

/-- Degree multiplicities of `sameDegTree₁`: `3` of degree `1`, `3` of degree `2`, `1` of degree
`3`. -/
theorem sameDegTree₁_degCounts :
    (∀ v : Fin 7, sameDegTree₁.degree v ∈ ({1, 2, 3} : Finset ℕ)) ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 1) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 2) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 3) = 1 :=
  ⟨fun v ↦ by fin_cases v <;> decide, by decide, by decide, by decide⟩

/-- Degree multiplicities of `sameDegTree₂`: `3` of degree `1`, `3` of degree `2`, `1` of degree
`3`. -/
theorem sameDegTree₂_degCounts :
    (∀ v : Fin 7, sameDegTree₂.degree v ∈ ({1, 2, 3} : Finset ℕ)) ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 1) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 2) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 3) = 1 :=
  ⟨fun v ↦ by fin_cases v <;> decide, by decide, by decide, by decide⟩

private lemma sigmaTotalPowerIrregularity_of_degCounts_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg_mem : ∀ v : V, G.degree v ∈ ({1, 2, 3} : Finset ℕ))
    (hc1 : #(Finset.univ.filter fun v : V ↦ G.degree v = 1) = 3)
    (hc2 : #(Finset.univ.filter fun v : V ↦ G.degree v = 2) = 3)
    (hc3 : #(Finset.univ.filter fun v : V ↦ G.degree v = 3) = 1)
    {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p = 9 + 3 * (1 : ℝ) ^ p + 3 * (2 : ℝ) ^ p := by
  rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_eq_sum_classes_of_subset hp _ hdeg_mem]
  have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have h23 : (2 : ℕ) ≠ 3 := by decide
  have hf1 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 1 < y) = {2, 3} := by decide
  have hf2 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 2 < y) = {3} := by decide
  have hf3 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 3 < y) = ∅ := by decide
  rw [Finset.sum_insert h12, Finset.sum_pair h23, hf1, hf2, hf3,
    Finset.sum_pair h23, Finset.sum_singleton, Finset.sum_empty, add_zero, hc1, hc2, hc3]
  norm_num [Real.one_rpow]
  ring

/-- Universal bound for any `7`-vertex simple graph with degrees in `{1, 2, 3}` and counts
`3, 3, 1`: its Albertson irregularity is at most `9` (in particular never `10`) and its total
irregularity `pairPowerDeviation 1 (fun v ↦ G.degree v)` equals `18` (never `22`). -/
theorem albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7)
    (hdeg_mem : ∀ v : V, G.degree v ∈ ({1, 2, 3} : Finset ℕ))
    (hc1 : #(Finset.univ.filter fun v : V ↦ G.degree v = 1) = 3)
    (hc2 : #(Finset.univ.filter fun v : V ↦ G.degree v = 2) = 3)
    (hc3 : #(Finset.univ.filter fun v : V ↦ G.degree v = 3) = 1) :
    G.albertsonIrregularity ≤ 9 ∧ pairPowerDeviation 1 (fun v ↦ G.degree v) = 18 := by
  classical
  have hirrTotal : pairPowerDeviation 1 (fun v ↦ G.degree v) = 18 := by
    have h := sigmaTotalPowerIrregularity_of_degCounts_seven G hdeg_mem hc1 hc2 hc3 one_pos
    rw [sigmaTotalPowerIrregularity_def] at h
    linarith [show (9 + 3 * (1 : ℝ) ^ (1 : ℝ) + 3 * (2 : ℝ) ^ (1 : ℝ)) = 18 by norm_num]
  refine ⟨?_, hirrTotal⟩
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc3
  have hc_mem : c ∈ Finset.univ.filter fun v : V ↦ G.degree v = 3 := by rw [hc_eq]; simp
  have hdc : G.degree c = 3 := (Finset.mem_filter.mp hc_mem).2
  have hne_c : ∀ v : V, v ≠ c → G.degree v = 1 ∨ G.degree v = 2 := fun v hvc ↦ by
    have hmem := hdeg_mem v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hv_mem : v ∈ ({c} : Finset V) :=
        hc_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
      exact hvc (Finset.mem_singleton.mp hv_mem)
  let F₁ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 1
  let F₂ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 2
  let F₃ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 3
  have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (F₁ ∪ F₂) F₃ := Finset.disjoint_left.mpr fun v h12 h3 ↦ by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
    · have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
  have huniv : F₁ ∪ F₂ ∪ F₃ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    change #(Finset.univ.filter fun v : V ↦ G.degree v = 1) +
      #(Finset.univ.filter fun v : V ↦ G.degree v = 2) +
      #(Finset.univ.filter fun v : V ↦ G.degree v = 3) = Fintype.card V
    rw [hc1, hc2, hc3, hcard]
  have hsum_deg : ∑ v : V, G.degree v = 12 := by
    have hcongr : ∀ d : ℕ,
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), G.degree v =
          #(Finset.univ.filter fun v : V ↦ G.degree v = d) * d := fun d ↦ by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
        smul_eq_mul]
    calc ∑ v : V, G.degree v
        = ∑ v ∈ F₁ ∪ F₂ ∪ F₃, G.degree v := by rw [huniv]
      _ = ∑ v ∈ F₁, G.degree v + ∑ v ∈ F₂, G.degree v + ∑ v ∈ F₃, G.degree v := by
          rw [Finset.sum_union hd123, Finset.sum_union hd12]
      _ = 12 := by rw [hcongr 1, hcongr 2, hcongr 3, hc1, hc2, hc3]
  have hEcard : #G.edgeFinset = 6 := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    omega
  let Ec : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ c ∈ e
  let Eother : Finset (Sym2 V) := G.edgeFinset \ Ec
  have hEc_card : #Ec = 3 := by
    rw [← hdc, ← G.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun v _ ↦ s(c, v))
      (fun v hv ↦ Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset c v).mp hv),
        Sym2.mem_iff.mpr (Or.inl rfl)⟩)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, hv⟩ | ⟨hcv₂, _⟩
        · exact hv
        · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset c v₂).mp hv₂) hcv₂))
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨hG, hcm⟩ := Finset.mem_filter.mp he
          have huv : G.Adj u v := G.mem_edgeFinset.mp hG
          rcases Sym2.mem_iff.mp hcm with rfl | rfl
          · exact ⟨v, (G.mem_neighborFinset c v).mpr huv, rfl⟩
          · exact ⟨u, (G.mem_neighborFinset c u).mpr huv.symm, Sym2.eq_swap⟩)
  have hEother_card : #Eother = 3 := by
    have hadd :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun e ↦ c ∈ e) G.edgeFinset)
    change #Eother + #Ec = #G.edgeFinset at hadd
    omega
  have hbd_all : ∀ u v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤ 2 := fun u v ↦ by
    have hu := hdeg_mem u
    have hv := hdeg_mem v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hu_le : (1 : ℝ) ≤ G.degree u ∧ (G.degree u : ℝ) ≤ 3 := by
      rcases hu with h | h | h <;> rw [h] <;> norm_num
    have hv_le : (1 : ℝ) ≤ G.degree v ∧ (G.degree v : ℝ) ≤ 3 := by
      rcases hv with h | h | h <;> rw [h] <;> norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd_other : ∀ e ∈ Eother,
      Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|,
        fun _ _ ↦ abs_sub_comm _ _⟩ e ≤ 1 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp he
      have huc : u ≠ c := fun h ↦ hnot (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he).1, Sym2.mem_iff.mpr (Or.inl h.symm)⟩)
      have hvc : v ≠ c := fun h ↦ hnot (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he).1, Sym2.mem_iff.mpr (Or.inr h.symm)⟩)
      have hu12 := hne_c u huc
      have hv12 := hne_c v hvc
      change |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤ 1
      rcases hu12 with h | h <;> rcases hv12 with h' | h' <;> rw [h, h'] <;> norm_num
  have hbd_c : ∀ e ∈ Ec,
      Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|,
        fun _ _ ↦ abs_sub_comm _ _⟩ e ≤ 2 := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => exact hbd_all u v
  rw [albertsonIrregularity_eq_sum_edgeFinset,
    ← Finset.sum_sdiff (Finset.filter_subset (fun e ↦ c ∈ e) G.edgeFinset)]
  have hs1 : ∑ e ∈ Eother, Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|,
      fun _ _ ↦ abs_sub_comm _ _⟩ e ≤ (#Eother : ℝ) * 1 := by
    calc ∑ e ∈ Eother, _ ≤ ∑ _e ∈ Eother, (1 : ℝ) := Finset.sum_le_sum hbd_other
      _ = (#Eother : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ e ∈ Ec, Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|,
      fun _ _ ↦ abs_sub_comm _ _⟩ e ≤ (#Ec : ℝ) * 2 := by
    calc ∑ e ∈ Ec, _ ≤ ∑ _e ∈ Ec, (2 : ℝ) := Finset.sum_le_sum hbd_c
      _ = (#Ec : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hEother_card] at hs1
  rw [hEc_card] at hs2
  norm_num at hs1 hs2
  linarith

/-- Total `σ`-irregularity of `sameDegTree₁` equals `24`. -/
theorem sameDegTree₁_sigmaTotalIrregularity : sameDegTree₁.sigmaTotalIrregularity = 24 := by
  obtain ⟨hmem, hc1, hc2, hc3⟩ := sameDegTree₁_degCounts
  rw [← sameDegTree₁.sigmaTotalPowerIrregularity_two,
    sigmaTotalPowerIrregularity_of_degCounts_seven sameDegTree₁ hmem hc1 hc2 hc3 two_pos]
  norm_num

/-- Total `σ`-irregularity of `sameDegTree₂` equals `24`. -/
theorem sameDegTree₂_sigmaTotalIrregularity : sameDegTree₂.sigmaTotalIrregularity = 24 := by
  obtain ⟨hmem, hc1, hc2, hc3⟩ := sameDegTree₂_degCounts
  rw [← sameDegTree₂.sigmaTotalPowerIrregularity_two,
    sigmaTotalPowerIrregularity_of_degCounts_seven sameDegTree₂ hmem hc1 hc2 hc3 two_pos]
  norm_num

/-- Total Albertson irregularity of `sameDegTree₁` equals `18`. -/
theorem sameDegTree₁_irrTotal : pairPowerDeviation 1 (fun v ↦ sameDegTree₁.degree v) = 18 := by
  obtain ⟨hmem, hc1, hc2, hc3⟩ := sameDegTree₁_degCounts
  exact (albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts sameDegTree₁
    (Fintype.card_fin 7) hmem hc1 hc2 hc3).2

/-- Total Albertson irregularity of `sameDegTree₂` equals `18`. -/
theorem sameDegTree₂_irrTotal : pairPowerDeviation 1 (fun v ↦ sameDegTree₂.degree v) = 18 := by
  obtain ⟨hmem, hc1, hc2, hc3⟩ := sameDegTree₂_degCounts
  exact (albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts sameDegTree₂
    (Fintype.card_fin 7) hmem hc1 hc2 hc3).2

private lemma sameDegTree₁_eval_edgeDegreeSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    2 * sameDegTree₁.edgeDegreeSum w hw = 4 * w 3 1 + 2 * w 3 2 + 4 * w 2 2 + 2 * w 2 1 := by
  have h2 := two_mul_edgeDegreeSum_eq_sum_neighborFinset sameDegTree₁ w hw
  rw [sum_univ_fin7] at h2
  have hn : sameDegTree₁.neighborFinset 0 = {1, 2, 3} ∧ sameDegTree₁.neighborFinset 1 = {0} ∧
      sameDegTree₁.neighborFinset 2 = {0} ∧ sameDegTree₁.neighborFinset 3 = {0, 4} ∧
      sameDegTree₁.neighborFinset 4 = {3, 5} ∧ sameDegTree₁.neighborFinset 5 = {4, 6} ∧
      sameDegTree₁.neighborFinset 6 = {5} := by decide
  have hd : sameDegTree₁.degree 0 = 3 ∧ sameDegTree₁.degree 1 = 1 ∧
      sameDegTree₁.degree 2 = 1 ∧ sameDegTree₁.degree 3 = 2 ∧ sameDegTree₁.degree 4 = 2 ∧
      sameDegTree₁.degree 5 = 2 ∧ sameDegTree₁.degree 6 = 1 := by decide
  rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2] at h2
  simp only [Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 3} : Finset (Fin 7))),
    Finset.sum_pair (by decide : (2 : Fin 7) ≠ 3), Finset.sum_pair (by decide : (0 : Fin 7) ≠ 4),
    Finset.sum_pair (by decide : (3 : Fin 7) ≠ 5), Finset.sum_pair (by decide : (4 : Fin 7) ≠ 6),
    Finset.sum_singleton, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2] at h2
  rw [h2, hw 1 3, hw 2 3, hw 1 2]; ring

private lemma sameDegTree₂_eval_edgeDegreeSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    2 * sameDegTree₂.edgeDegreeSum w hw = 2 * w 3 1 + 4 * w 3 2 + 2 * w 2 2 + 4 * w 2 1 := by
  have h2 := two_mul_edgeDegreeSum_eq_sum_neighborFinset sameDegTree₂ w hw
  rw [sum_univ_fin7] at h2
  have hn : sameDegTree₂.neighborFinset 0 = {1, 2, 4} ∧ sameDegTree₂.neighborFinset 1 = {0} ∧
      sameDegTree₂.neighborFinset 2 = {0, 3} ∧ sameDegTree₂.neighborFinset 3 = {2} ∧
      sameDegTree₂.neighborFinset 4 = {0, 5} ∧ sameDegTree₂.neighborFinset 5 = {4, 6} ∧
      sameDegTree₂.neighborFinset 6 = {5} := by decide
  have hd : sameDegTree₂.degree 0 = 3 ∧ sameDegTree₂.degree 1 = 1 ∧
      sameDegTree₂.degree 2 = 2 ∧ sameDegTree₂.degree 3 = 1 ∧ sameDegTree₂.degree 4 = 2 ∧
      sameDegTree₂.degree 5 = 2 ∧ sameDegTree₂.degree 6 = 1 := by decide
  rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2] at h2
  simp only [Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 4} : Finset (Fin 7))),
    Finset.sum_pair (by decide : (2 : Fin 7) ≠ 4), Finset.sum_pair (by decide : (0 : Fin 7) ≠ 3),
    Finset.sum_pair (by decide : (0 : Fin 7) ≠ 5), Finset.sum_pair (by decide : (4 : Fin 7) ≠ 6),
    Finset.sum_singleton, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2] at h2
  rw [h2, hw 1 3, hw 2 3, hw 1 2]; ring

/-- Edgewise `σ`-irregularity of `sameDegTree₁` equals `10`. -/
theorem sameDegTree₁_sigmaIrregularity : sameDegTree₁.sigmaIrregularity = 10 := by
  have h := sameDegTree₁_eval_edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) fun _ _ ↦ by ring
  rw [← sigmaIrregularity_def] at h; norm_num at h; linarith

/-- Edgewise `σ`-irregularity of `sameDegTree₂` equals `8`. -/
theorem sameDegTree₂_sigmaIrregularity : sameDegTree₂.sigmaIrregularity = 8 := by
  have h := sameDegTree₂_eval_edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) fun _ _ ↦ by ring
  rw [← sigmaIrregularity_def] at h; norm_num at h; linarith

/-- Albertson irregularity of `sameDegTree₁` equals `6`. -/
theorem sameDegTree₁_albertsonIrregularity : sameDegTree₁.albertsonIrregularity = 6 := by
  have h := sameDegTree₁_eval_edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|)
    fun _ _ ↦ abs_sub_comm _ _
  rw [← albertsonIrregularity_def] at h; norm_num at h; linarith

/-- Albertson irregularity of `sameDegTree₂` equals `6`. -/
theorem sameDegTree₂_albertsonIrregularity : sameDegTree₂.albertsonIrregularity = 6 := by
  have h := sameDegTree₂_eval_edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|)
    fun _ _ ↦ abs_sub_comm _ _
  rw [← albertsonIrregularity_def] at h; norm_num at h; linarith

/-- `sameDegTree₁` and `sameDegTree₂` are non-isomorphic. -/
theorem not_nonempty_iso_sameDegTree : ¬ Nonempty (sameDegTree₁ ≃g sameDegTree₂) := by
  rintro ⟨e⟩
  have heq := e.sigmaIrregularity_eq
  rw [sameDegTree₁_sigmaIrregularity, sameDegTree₂_sigmaIrregularity] at heq
  norm_num at heq

/-- Complete `7`-vertex same-degree-sequence witness: `sameDegTree₁` and `sameDegTree₂` are
non-isomorphic trees sharing degree multiplicities `(3, 3, 1)` on `{1, 2, 3}`,
`sigmaTotalIrregularity = 24`, `pairPowerDeviation 1 (degree ·) = 18`, and
`albertsonIrregularity = 6`, yet differing in `sigmaIrregularity` (`10` vs `8`). -/
theorem same_deg_seq_distinct_sigmaIrregularity_witness :
    sameDegTree₁.IsTree ∧ sameDegTree₂.IsTree ∧
      ¬ Nonempty (sameDegTree₁ ≃g sameDegTree₂) ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 1) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 2) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₁.degree v = 3) = 1 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 1) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 2) = 3 ∧
      #(Finset.univ.filter fun v : Fin 7 ↦ sameDegTree₂.degree v = 3) = 1 ∧
      sameDegTree₁.sigmaTotalIrregularity = 24 ∧
      sameDegTree₂.sigmaTotalIrregularity = 24 ∧
      pairPowerDeviation 1 (fun v ↦ sameDegTree₁.degree v) = 18 ∧
      pairPowerDeviation 1 (fun v ↦ sameDegTree₂.degree v) = 18 ∧
      sameDegTree₁.albertsonIrregularity = 6 ∧
      sameDegTree₂.albertsonIrregularity = 6 ∧
      sameDegTree₁.sigmaIrregularity = 10 ∧
      sameDegTree₂.sigmaIrregularity = 8 :=
  ⟨isTree_sameDegTree₁, isTree_sameDegTree₂, not_nonempty_iso_sameDegTree,
    sameDegTree₁_degCounts.2.1, sameDegTree₁_degCounts.2.2.1, sameDegTree₁_degCounts.2.2.2,
    sameDegTree₂_degCounts.2.1, sameDegTree₂_degCounts.2.2.1, sameDegTree₂_degCounts.2.2.2,
    sameDegTree₁_sigmaTotalIrregularity, sameDegTree₂_sigmaTotalIrregularity,
    sameDegTree₁_irrTotal, sameDegTree₂_irrTotal,
    sameDegTree₁_albertsonIrregularity, sameDegTree₂_albertsonIrregularity,
    sameDegTree₁_sigmaIrregularity, sameDegTree₂_sigmaIrregularity⟩

end SameDegreeSequenceWitness

/-! ### Pair-Counting and Extremality Helpers -/

section PairCounting

private def diffPairs {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) :
    Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (f u ≠ f v), fun _ _ ↦ by simp [ne_comm]⟩ e = true

private def samePairs {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) :
    Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (f u = f v), fun _ _ ↦ by simp [eq_comm]⟩ e = true

private lemma card_diffPairs_add_card_samePairs {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) :
    #(diffPairs f) + #(samePairs f) = (Fintype.card V).choose 2 := by
  have hdisj : Disjoint (diffPairs f) (samePairs f) := by
    rw [Finset.disjoint_left]
    intro e hd hs
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : f u ≠ f v := by simpa [diffPairs] using (Finset.mem_filter.mp hd).2
      have h2 : f u = f v := by simpa [samePairs] using (Finset.mem_filter.mp hs).2
      exact h1 h2
  have hunion : diffPairs f ∪ samePairs f = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, diffPairs, samePairs, Finset.mem_filter, Sym2.lift_mk,
        decide_eq_true_eq]
      tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

private lemma pairPowerDeviation_le_card_diffPairs_mul_rpow {V : Type*} [Fintype V]
    [DecidableEq V] {p M : ℝ} (hp : 0 < p) (f : V → ℕ)
    (hM : ∀ u v : V, |(f u : ℝ) - (f v : ℝ)| ≤ M) :
    pairPowerDeviation p f ≤ (#(diffPairs f) : ℝ) * M ^ p := by
  let w : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p, fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩
  rw [pairPowerDeviation_eq_sum_top_edgeFinset,
    ← Finset.sum_sdiff (show diffPairs f ⊆ (⊤ : SimpleGraph V).edgeFinset from
      Finset.filter_subset _ _)]
  have hzero : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ diffPairs f, w e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨htop, hnot⟩ := Finset.mem_sdiff.mp he
      have heq : f u = f v := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨htop, by simp [hne]⟩)
      change |(f u : ℝ) - (f v : ℝ)| ^ p = 0
      rw [heq, sub_self, abs_zero, Real.zero_rpow hp.ne']
  have hle : ∑ e ∈ diffPairs f, w e ≤ (#(diffPairs f) : ℝ) * M ^ p := by
    calc ∑ e ∈ diffPairs f, w e
        ≤ ∑ _e ∈ diffPairs f, M ^ p := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u v => exact Real.rpow_le_rpow (abs_nonneg _) (hM u v) hp.le
      _ = (#(diffPairs f) : ℝ) * M ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma two_le_card_samePairs_of_card_image_le {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) (himg : (Finset.univ.image f).card + 2 ≤ Fintype.card V) :
    2 ≤ #(samePairs f) := by
  let img := Finset.univ.image f
  let fib : ℕ → Finset V := fun d ↦ Finset.univ.filter fun v ↦ f v = d
  have hsum : ∑ d ∈ img, (fib d).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun v _ ↦
      Finset.mem_image_of_mem f (Finset.mem_univ v)).symm
  have hpos : ∀ d ∈ img, 1 ≤ (fib d).card := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨v, _, rfl⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  have hadd : ∑ d ∈ img, ((fib d).card - 1) + img.card = ∑ d ∈ img, (fib d).card := by
    calc ∑ d ∈ img, ((fib d).card - 1) + img.card
        = ∑ d ∈ img, ((fib d).card - 1) + ∑ _d ∈ img, 1 := by simp
      _ = ∑ d ∈ img, (((fib d).card - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ d ∈ img, (fib d).card :=
          Finset.sum_congr rfl fun d hd ↦ by have := hpos d hd; omega
  have hexcess : 2 ≤ ∑ d ∈ img, ((fib d).card - 1) := by
    change img.card + 2 ≤ Fintype.card V at himg
    omega
  have hmem_same : ∀ {d : ℕ} {u v : V}, u ∈ fib d → v ∈ fib d → u ≠ v →
      s(u, v) ∈ samePairs f := fun hu hv huv ↦
    Finset.mem_filter.mpr ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr huv,
      by simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]⟩
  by_cases hthree : ∃ d ∈ img, 3 ≤ (fib d).card
  · rcases hthree with ⟨d, _, hd3⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (fib d).card)
    have hcard_er : 0 < (((fib d).erase u).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
    rcases Finset.mem_erase.mp hw with ⟨hwv, hwu'⟩
    rcases Finset.mem_erase.mp hwu' with ⟨hwu, hwf⟩
    have hne : s(u, v) ≠ s(u, w) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, hvw⟩ | ⟨huw, _⟩
      · exact hwv hvw.symm
      · exact hwu huw.symm
    have hsub : ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆ samePairs f := fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hmem_same hu hv huv
      · rw [Finset.mem_singleton] at he'; subst he'; exact hmem_same hu hwf hwu.symm
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
  · push Not at hthree
    have hex1 : ∃ d₁ ∈ img, 2 ≤ (fib d₁).card := by
      by_contra hno; push Not at hno
      have hz : ∑ d ∈ img, ((fib d).card - 1) = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by have := hno d hd; omega
      omega
    rcases hex1 with ⟨d₁, hd₁, hcard1⟩
    have hrest_sum : 1 ≤ ∑ d ∈ img.erase d₁, ((fib d).card - 1) := by
      have := Finset.add_sum_erase img (fun d ↦ (fib d).card - 1) hd₁
      have := hthree d₁ hd₁
      omega
    have hex2 : ∃ d₂ ∈ img.erase d₁, 2 ≤ (fib d₂).card := by
      by_contra hno; push Not at hno
      have hz : ∑ d ∈ img.erase d₁, ((fib d).card - 1) = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by have := hno d hd; omega
      omega
    rcases hex2 with ⟨d₂, hd₂_mem, hcard2⟩
    have hd₂₁ : d₂ ≠ d₁ := (Finset.mem_erase.mp hd₂_mem).1
    obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (fib d₁).card)
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (fib d₂).card)
    have hne : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ by
      have hfu₁ : f u₁ = d₁ := (Finset.mem_filter.mp hu₁).2
      have hfu₂ : f u₂ = d₂ := (Finset.mem_filter.mp hu₂).2
      have hfv₂ : f v₂ = d₂ := (Finset.mem_filter.mp hv₂).2
      rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hd₂₁ (by rw [← hfu₂, ← hu, hfu₁])
      · exact hd₂₁ (by rw [← hfv₂, ← hu, hfu₁])
    have hsub : ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)) ⊆ samePairs f := fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hmem_same hu₁ hv₁ huv₁
      · rw [Finset.mem_singleton] at he'; subst he'; exact hmem_same hu₂ hv₂ huv₂
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- Real-cast identity `((n.choose 2 - k : ℕ) : ℝ) = (n ^ 2 - n - 2 * k) / 2` for `n ≥ 4` and
`k ≤ 2`. -/
theorem cast_choose_two_sub {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) :
    ((n.choose 2 - k : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ) - 2 * (k : ℝ)) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hmul : 12 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 3 ≤ n - 1)
  have hge : k ≤ n.choose 2 := by omega
  rw [Nat.cast_sub hge]
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  linarith

/-- Reusable pair-counting upper bound: if `f : V → ℕ` on a vertex type of size `n ≥ 4` takes at
most `n - 2` distinct values and has pairwise differences bounded by `M ≥ 0`, then for `p > 0`,
`pairPowerDeviation p f ≤ ((n.choose 2 - 2 : ℕ) : ℝ) * M ^ p`. -/
theorem pairPowerDeviation_le_sub_two_mul_rpow_of_card_image_le
    {V : Type*} [Fintype V] {p M : ℝ} (hp : 0 < p) (hM0 : 0 ≤ M)
    (f : V → ℕ) (hcard : 4 ≤ Fintype.card V)
    (himg : (Finset.univ.image f).card + 2 ≤ Fintype.card V)
    (hM : ∀ u v : V, |(f u : ℝ) - (f v : ℝ)| ≤ M) :
    pairPowerDeviation p f ≤ (((Fintype.card V).choose 2 - 2 : ℕ) : ℝ) * M ^ p := by
  classical
  have hge2 : 2 ≤ (Fintype.card V).choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 12 ≤ Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_le_mul hcard (by omega : 3 ≤ Fintype.card V - 1)
    omega
  have hsame : 2 ≤ #(samePairs f) := two_le_card_samePairs_of_card_image_le f himg
  have hdiff_le : #(diffPairs f) ≤ (Fintype.card V).choose 2 - 2 := by
    have hsum := card_diffPairs_add_card_samePairs f
    omega
  have hbound := pairPowerDeviation_le_card_diffPairs_mul_rpow hp f hM
  have hcast_le : (#(diffPairs f) : ℝ) ≤ (((Fintype.card V).choose 2 - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hge2, Nat.cast_ofNat]
    have hle_real : (#(diffPairs f) : ℝ) + 2 ≤ ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast (show #(diffPairs f) + 2 ≤ (Fintype.card V).choose 2 by omega)
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_right hcast_le (Real.rpow_nonneg hM0 p))

private lemma card_diffPairs_antiregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAntiregular) :
    #(diffPairs fun u ↦ G.degree u) = (Fintype.card V).choose 2 - 1 := by
  obtain ⟨d₀, hd₀_card, _⟩ := hG.existsUnique_degree_card_eq_two
  rcases Finset.card_eq_two.mp hd₀_card with ⟨u₀, v₀, huv₀, hfib₀⟩
  have hsame : samePairs (fun u ↦ G.degree u) = {s(u₀, v₀)} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun e he ↦ ?_⟩
    · have hu₀ : u₀ ∈ Finset.univ.filter fun v : V ↦ G.degree v = d₀ := by rw [hfib₀]; simp
      have hv₀ : v₀ ∈ Finset.univ.filter fun v : V ↦ G.degree v = d₀ := by rw [hfib₀]; simp
      have hdu₀ : G.degree u₀ = d₀ := (Finset.mem_filter.mp hu₀).2
      have hdv₀ : G.degree v₀ = d₀ := (Finset.mem_filter.mp hv₀).2
      exact Finset.mem_filter.mpr
        ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr huv₀, by simp [hdu₀, hdv₀]⟩
    · induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨htop, hsame_uv⟩ := Finset.mem_filter.mp he
        have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeFinset.mp htop
        have hdeg_uv : G.degree u = G.degree v := by simpa using hsame_uv
        have h2 : 2 ≤ (Finset.univ.filter fun w : V ↦ G.degree w = G.degree u).card := by
          refine (Finset.card_pair huv).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton] at hw'; subst hw'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_uv.symm⟩
        obtain ⟨_, _, hd₁_uniq⟩ := hG.existsUnique_repeated_degree
        have hd_eq : G.degree u = d₀ :=
          (hd₁_uniq _ h2).trans
            (hd₁_uniq d₀ (show 2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d₀).card by
              omega)).symm
        have hu_mem : u ∈ ({u₀, v₀} : Finset V) :=
          hfib₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_eq⟩
        have hv_mem : v ∈ ({u₀, v₀} : Finset V) :=
          hfib₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_uv.symm.trans hd_eq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
  have hsum := card_diffPairs_add_card_samePairs (fun u ↦ G.degree u)
  rw [hsame, Finset.card_singleton] at hsum
  omega

private lemma card_choose_two_lt_sigmaTotalPowerIrregularity_of_isAntiregular
    {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAntiregular) :
    ((n : ℝ) ^ 2 - (n : ℝ) - 2) / 2 < G.sigmaTotalPowerIrregularity p := by
  classical
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hex_gap : ∃ u v : V, 2 ≤ |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
    by_cases h0 : 0 ∈ G.degreeFinset
    · have hfin := hG.degreeFinset_eq_of_zero_mem h0
      rcases (G.mem_degreeFinset_iff 0).mp h0 with ⟨u, hu⟩
      rcases (G.mem_degreeFinset_iff (n - 2)).mp
        (by rw [hfin, hcard, Finset.mem_Icc]; omega) with ⟨v, hv⟩
      refine ⟨u, v, ?_⟩
      rw [hu, hv, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      linarith
    · have hfin := hG.degreeFinset_eq_of_zero_notMem h0
      rcases (G.mem_degreeFinset_iff 1).mp
        (by rw [hfin, hcard, Finset.mem_Icc]; omega) with ⟨u, hu⟩
      rcases (G.mem_degreeFinset_iff (n - 1)).mp
        (by rw [hfin, hcard, Finset.mem_Icc]; omega) with ⟨v, hv⟩
      refine ⟨u, v, ?_⟩
      rw [hu, hv, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  rcases hex_gap with ⟨u, v, huv⟩
  have hlt := G.card_distinct_degree_pairs_lt_sigmaTotalPowerIrregularity hp huv
  change (#(diffPairs fun w ↦ G.degree w) : ℝ) < G.sigmaTotalPowerIrregularity p at hlt
  rw [card_diffPairs_antiregular hG, hcard, cast_choose_two_sub hn (by omega : 1 ≤ 2)] at hlt
  simpa using hlt

private lemma degree_abs_sub_le_card_sub_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 2 ≤ n) (u v : V) :
    |(H.degree u : ℝ) - (H.degree v : ℝ)| ≤ (n : ℝ) - 2 := by
  have hnot := not_zero_and_card_sub_one_mem_degreeFinset H (by omega)
  have hlt_u : H.degree u < n := hcard ▸ H.degree_lt_card_verts u
  have hlt_v : H.degree v < n := hcard ▸ H.degree_lt_card_verts v
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  by_cases h0 : 0 ∈ H.degreeFinset
  · have hno : n - 1 ∉ H.degreeFinset := fun hm ↦ hnot ⟨h0, hcard ▸ hm⟩
    have hdu : H.degree u ≤ n - 2 := by
      have : H.degree u ≠ n - 1 := fun h ↦ hno (h ▸ H.degree_mem_degreeFinset u); omega
    have hdv : H.degree v ≤ n - 2 := by
      have : H.degree v ≠ n - 1 := fun h ↦ hno (h ▸ H.degree_mem_degreeFinset v); omega
    have hdu_r : (H.degree u : ℝ) ≤ (n : ℝ) - 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hdu; rwa [Nat.cast_sub hn, Nat.cast_ofNat] at this
    have hdv_r : (H.degree v : ℝ) ≤ (n : ℝ) - 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hdv; rwa [Nat.cast_sub hn, Nat.cast_ofNat] at this
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (H.degree v)],
      by linarith [Nat.cast_nonneg (α := ℝ) (H.degree u)]⟩
  · have hdu : 1 ≤ H.degree u := by
      by_contra hlt; exact h0 ((by omega : H.degree u = 0) ▸ H.degree_mem_degreeFinset u)
    have hdv : 1 ≤ H.degree v := by
      by_contra hlt; exact h0 ((by omega : H.degree v = 0) ▸ H.degree_mem_degreeFinset v)
    have hdu1 : (1 : ℝ) ≤ (H.degree u : ℝ) := Nat.one_le_cast.mpr hdu
    have hdv1 : (1 : ℝ) ≤ (H.degree v : ℝ) := Nat.one_le_cast.mpr hdv
    have hdu_r : (H.degree u : ℝ) ≤ (n : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (by omega : H.degree u ≤ n - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    have hdv_r : (H.degree v : ℝ) ≤ (n : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (by omega : H.degree v ≤ n - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sigmaTotalPowerIrregularity_le_of_not_isAntiregular {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : ¬ H.IsAntiregular) :
    H.sigmaTotalPowerIrregularity p ≤
      (((n : ℝ) ^ 2 - (n : ℝ) - 4) / 2) * ((n : ℝ) - 2) ^ p := by
  classical
  have hle1 : H.degreeComplexity ≤ n - 1 := hcard ▸ H.degreeComplexity_le_card_sub_one (by omega)
  have hne1 : H.degreeComplexity ≠ n - 1 := fun heq ↦
    hH ((H.isAntiregular_iff).mpr ⟨by omega, hcard.symm ▸ heq⟩)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hbound := pairPowerDeviation_le_sub_two_mul_rpow_of_card_image_le hp hn2
    (fun u ↦ H.degree u) (hcard ▸ hn)
    (by rw [← degreeFinset_def, ← degreeComplexity_def, hcard]; omega)
    (fun u v ↦ degree_abs_sub_le_card_sub_two H hcard (by omega) u v)
  rw [hcard, cast_choose_two_sub hn le_rfl] at hbound
  rw [sigmaTotalPowerIrregularity_def]
  norm_num at hbound
  exact hbound

private lemma sigmaTotalPowerIrregularity_eq_of_isAntiregular {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsAntiregular) (hH : H.IsAntiregular) (p : ℝ) :
    H.sigmaTotalPowerIrregularity p = G.sigmaTotalPowerIrregularity p := by
  classical
  have hval : ∀ {K : SimpleGraph V} [DecidableRel K.Adj], K.IsAntiregular →
      K.sigmaTotalPowerIrregularity p =
        (antiregularGraph (Fintype.card V)).sigmaTotalPowerIrregularity p := by
    intro K _ hK
    rcases (isAntiregular_iff_nonempty_iso_or_compl K).mp hK with ⟨_, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
    · exact e.sigmaTotalPowerIrregularity_eq p
    · rw [e.sigmaTotalPowerIrregularity_eq p, sigmaTotalPowerIrregularity_compl]
  exact (hval hH).trans (hval hG).symm

private lemma sigmaTotalPowerIrregularity_lt_of_not_isAntiregular_of_isAntiregular
    {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp_le : p ≤ Real.logb ((n : ℝ) - 2)
      (((n : ℝ) ^ 2 - (n : ℝ) - 2) / ((n : ℝ) ^ 2 - (n : ℝ) - 4)))
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsAntiregular) (hH : ¬ H.IsAntiregular) :
    H.sigmaTotalPowerIrregularity p < G.sigmaTotalPowerIrregularity p := by
  classical
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hb_gt1 : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) - 4 := by nlinarith
  have hnum_pos : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) - 2 := by linarith
  have hrpow_le : ((n : ℝ) - 2) ^ p ≤
      ((n : ℝ) - 2) ^ Real.logb ((n : ℝ) - 2)
        (((n : ℝ) ^ 2 - (n : ℝ) - 2) / ((n : ℝ) ^ 2 - (n : ℝ) - 4)) :=
    Real.rpow_le_rpow_of_exponent_le hb_gt1.le hp_le
  rw [Real.rpow_logb (by linarith) hb_gt1.ne' (div_pos hnum_pos hden_pos)] at hrpow_le
  have hH_le := sigmaTotalPowerIrregularity_le_of_not_isAntiregular hcard hn hp0 hH
  have hG_gt := card_choose_two_lt_sigmaTotalPowerIrregularity_of_isAntiregular hcard hn hp0 hG
  have hmid : (((n : ℝ) ^ 2 - (n : ℝ) - 4) / 2) * ((n : ℝ) - 2) ^ p ≤
      ((n : ℝ) ^ 2 - (n : ℝ) - 2) / 2 := by
    calc (((n : ℝ) ^ 2 - (n : ℝ) - 4) / 2) * ((n : ℝ) - 2) ^ p
        ≤ (((n : ℝ) ^ 2 - (n : ℝ) - 4) / 2) *
            (((n : ℝ) ^ 2 - (n : ℝ) - 2) / ((n : ℝ) ^ 2 - (n : ℝ) - 4)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by linarith)
      _ = ((n : ℝ) ^ 2 - (n : ℝ) - 2) / 2 := by
          rw [div_mul_div_comm, mul_comm (((n : ℝ) ^ 2 - (n : ℝ) - 4)),
            mul_div_mul_right _ _ hden_pos.ne']
  linarith

end PairCounting

/-! ### Section 2.1: General Graphs -/

section GeneralGraphs

/-- Trivial `n = 2` case: every simple graph `G` on a `2`-element vertex type `V` is both regular
and antiregular, satisfies `G.sigmaTotalPowerIrregularity p = 0`, and trivially maximizes
`sigmaTotalPowerIrregularity p` for every `p > 0`. -/
theorem thm_gr_trivial_two {p : ℝ} (hp0 : 0 < p) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsRegular ∧ G.IsAntiregular ∧ G.sigmaTotalPowerIrregularity p = 0 ∧
      ((∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) ↔
        G.IsAntiregular) := by
  classical
  have is_reg_and_anti : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.IsRegular ∧ K.IsAntiregular := fun K _ ↦ by
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
    let u₀ : V := e.symm 0
    let u₁ : V := e.symm 1
    have hu_eq : ∀ v : V, v = u₀ ∨ v = u₁ := fun v ↦ by
      have hv : e v = 0 ∨ e v = 1 := Fin.exists_fin_two.mp ⟨e v, rfl⟩
      rcases hv with h0 | h1
      · left; exact (e.symm_apply_apply v).symm.trans (congrArg e.symm h0)
      · right; exact (e.symm_apply_apply v).symm.trans (congrArg e.symm h1)
    have hdeg_eq : K.degree u₀ = K.degree u₁ := by
      rw [← K.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun _ _ ↦ u₀) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ _ ↦ ?_)
        (fun w hw ↦ ?_)
      · have hw1 : w = u₁ := (hu_eq w).resolve_left
          (K.ne_of_adj ((K.mem_neighborFinset u₀ w).mp hw)).symm
        exact (K.mem_neighborFinset u₁ u₀).mpr (hw1 ▸ (K.mem_neighborFinset u₀ w).mp hw).symm
      · have h1 : w₁ = u₁ := (hu_eq w₁).resolve_left
          (K.ne_of_adj ((K.mem_neighborFinset u₀ w₁).mp hw₁)).symm
        have h2 : w₂ = u₁ := (hu_eq w₂).resolve_left
          (K.ne_of_adj ((K.mem_neighborFinset u₀ w₂).mp hw₂)).symm
        exact h1.trans h2.symm
      · have hw0 : w = u₀ := (hu_eq w).resolve_right
          (K.ne_of_adj ((K.mem_neighborFinset u₁ w).mp hw)).symm
        exact ⟨u₁, (K.mem_neighborFinset u₀ u₁).mpr
          (hw0 ▸ (K.mem_neighborFinset u₁ w).mp hw).symm, hw0.symm⟩
    have hreg : K.IsRegular := (K.isRegular_iff).mpr ⟨K.degree u₀, fun v ↦ by
      rcases hu_eq v with rfl | rfl
      · rfl
      · exact hdeg_eq.symm⟩
    have hfin : K.degreeFinset = {K.degree u₀} := by
      ext d
      rw [K.mem_degreeFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨v, rfl⟩
        rcases hu_eq v with rfl | rfl
        · rfl
        · exact hdeg_eq.symm
      · rintro rfl
        exact ⟨u₀, rfl⟩
    have hanti : K.IsAntiregular := by
      rw [isAntiregular_iff, hcard, degreeComplexity_def, hfin, Finset.card_singleton]
      decide
    exact ⟨hreg, hanti⟩
  obtain ⟨hreg, hanti⟩ := is_reg_and_anti G
  have hzero : G.sigmaTotalPowerIrregularity p = 0 :=
    hreg.sigmaTotalPowerIrregularity_eq_zero hp0
  refine ⟨hreg, hanti, hzero, ⟨fun _ ↦ hanti, fun _ H _ ↦ ?_⟩⟩
  rw [(is_reg_and_anti H).1.sigmaTotalPowerIrregularity_eq_zero hp0, hzero]

/-- Trivial `n = 3` case: on a `3`-element vertex type `V`, every antiregular graph satisfies
`G.sigmaTotalPowerIrregularity p = 2` for every `p > 0`, every non-antiregular graph is regular
with `G.sigmaTotalPowerIrregularity p = 0`, and `G` maximizes `sigmaTotalPowerIrregularity p` if
and only if `G` is antiregular. -/
theorem thm_gr_trivial_three {p : ℝ} (hp0 : 0 < p) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsAntiregular → G.sigmaTotalPowerIrregularity p = 2) ∧
      (¬ G.IsAntiregular → G.IsRegular ∧ G.sigmaTotalPowerIrregularity p = 0) ∧
      ((∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) ↔
        G.IsAntiregular) := by
  classical
  have hanti_val : ∀ (K : SimpleGraph V) [DecidableRel K.Adj], K.IsAntiregular →
      K.sigmaTotalPowerIrregularity p = 2 := fun K _ hK ↦ by
    have h3 : (antiregularGraph 3).sigmaTotalPowerIrregularity p = 2 := by
      rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_fin]
      have hdeg0 : (antiregularGraph 3).degree 0 = 1 := by simp [degree_antiregularGraph]
      have hdeg1 : (antiregularGraph 3).degree 1 = 1 := by simp [degree_antiregularGraph]
      have hdeg2 : (antiregularGraph 3).degree 2 = 2 := by simp [degree_antiregularGraph]
      have hf0 : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) < j) = {1, 2} := by decide
      have hf1 : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) < j) = {2} := by decide
      have hf2 : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) < j) = ∅ := by decide
      rw [Fin.sum_univ_three, hf0, hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton,
        Finset.sum_empty, hdeg0, hdeg1, hdeg2]
      norm_num [Real.zero_rpow hp0.ne', Real.one_rpow]
    rcases (isAntiregular_iff_nonempty_iso_or_compl K).mp hK with ⟨_, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
    · rw [e.sigmaTotalPowerIrregularity_eq p, hcard, h3]
    · rw [e.sigmaTotalPowerIrregularity_eq p, sigmaTotalPowerIrregularity_compl, hcard, h3]
  have hnot_anti_reg : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      ¬ K.IsAntiregular → K.IsRegular := fun K _ hnot ↦ by
    have hle : K.degreeComplexity ≤ 2 := by
      simpa [hcard] using K.degreeComplexity_le_card_sub_one (by omega)
    have hne2 : K.degreeComplexity ≠ 2 := fun heq ↦
      hnot ((K.isAntiregular_iff).mpr ⟨by omega, by omega⟩)
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 < K.degreeFinset.card :=
      Finset.card_pos.mpr ⟨K.degree v₀, K.degree_mem_degreeFinset v₀⟩
    have hc1 : K.degreeFinset.card = 1 := by rw [degreeComplexity_def] at hle hne2; omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc1
    refine (K.isRegular_iff).mpr ⟨d, fun v ↦ ?_⟩
    have hv : K.degree v ∈ ({d} : Finset ℕ) := hd ▸ K.degree_mem_degreeFinset v
    exact Finset.mem_singleton.mp hv
  have hG_not : ¬ G.IsAntiregular → G.IsRegular ∧ G.sigmaTotalPowerIrregularity p = 0 :=
    fun hnot ↦
      let hreg := hnot_anti_reg G hnot; ⟨hreg, hreg.sigmaTotalPowerIrregularity_eq_zero hp0⟩
  refine ⟨hanti_val G, hG_not, ⟨fun hmax ↦ ?_, fun hG H _ ↦ ?_⟩⟩
  · by_contra hnot
    let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let H : SimpleGraph V := (antiregularGraph 3).comap e.symm
    have hH : H.IsAntiregular :=
      (Iso.isAntiregular_iff (Iso.comap e.symm (antiregularGraph 3))).mpr
        (isAntiregular_antiregularGraph (by decide))
    have hH2 := hanti_val H hH
    have hG0 := (hG_not hnot).2
    have hle := hmax H
    linarith
  · rw [hanti_val G hG]
    by_cases hH : H.IsAntiregular
    · exact le_of_eq (hanti_val H hH)
    · rw [(hnot_anti_reg H hH).sigmaTotalPowerIrregularity_eq_zero hp0]
      norm_num

/-- For `n ≥ 4` and `0 < p ≤ log_{n - 2} ((n^2 - n - 2) / (n^2 - n - 4))`, a simple graph `G`
on an `n`-element vertex type `V` maximizes `sigmaTotalPowerIrregularity p` if and only if `G` is
antiregular. -/
theorem thm_gr_bin {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp_le : p ≤ Real.logb ((n : ℝ) - 2)
      (((n : ℝ) ^ 2 - (n : ℝ) - 2) / ((n : ℝ) ^ 2 - (n : ℝ) - 4)))
    {V : Type*} [Fintype V] (hcard : Fintype.card V = n)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) ↔ G.IsAntiregular := by
  constructor
  · intro hmax
    by_contra hnot
    classical
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let H : SimpleGraph V := (antiregularGraph n).comap e.symm
    have hH : H.IsAntiregular :=
      (Iso.isAntiregular_iff (Iso.comap e.symm (antiregularGraph n))).mpr
        (isAntiregular_antiregularGraph (by omega))
    have hlt := sigmaTotalPowerIrregularity_lt_of_not_isAntiregular_of_isAntiregular
      hcard hn hp0 hp_le hH hnot
    have hle := hmax H
    linarith
  · intro hG H _
    by_cases hH : H.IsAntiregular
    · exact le_of_eq (sigmaTotalPowerIrregularity_eq_of_isAntiregular hG hH p)
    · exact (sigmaTotalPowerIrregularity_lt_of_not_isAntiregular_of_isAntiregular
        hcard hn hp0 hp_le hG hH).le

/-- Non-vacuity witness on `Fin 4`: at `p = Real.logb 2 (5 / 4)`, `antiregularGraph 4`
maximizes `sigmaTotalPowerIrregularity p` among all simple graphs on `Fin 4` and strictly exceeds
`pathGraph 4`. -/
theorem thm_gr_bin_witness_fin_four :
    let p : ℝ := Real.logb 2 (5 / 4)
    Nontrivial (Fin 4) ∧
      0 < p ∧
      (∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj],
        H.sigmaTotalPowerIrregularity p ≤ (antiregularGraph 4).sigmaTotalPowerIrregularity p) ∧
      (pathGraph 4).sigmaTotalPowerIrregularity p <
        (antiregularGraph 4).sigmaTotalPowerIrregularity p := by
  intro p
  have hp0 : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hbound : p ≤ Real.logb ((4 : ℝ) - 2)
      (((4 : ℝ) ^ 2 - (4 : ℝ) - 2) / ((4 : ℝ) ^ 2 - (4 : ℝ) - 4)) := by
    have heq : (((4 : ℝ) ^ 2 - (4 : ℝ) - 2) / ((4 : ℝ) ^ 2 - (4 : ℝ) - 4)) = 5 / 4 := by norm_num
    rw [show (4 : ℝ) - 2 = 2 by norm_num, heq]
  have hmax := (thm_gr_bin (n := 4) (by omega) hp0 hbound (Fintype.card_fin 4)
    (antiregularGraph 4)).mpr isAntiregular_antiregularGraph_four
  have hstrict := sigmaTotalPowerIrregularity_lt_of_not_isAntiregular_of_isAntiregular
    (Fintype.card_fin 4) (by omega) hp0 hbound isAntiregular_antiregularGraph_four
    not_isAntiregular_pathGraph_four
  exact ⟨inferInstance, hp0, hmax, hstrict⟩

end GeneralGraphs

/-! ### Exponent Comparison, Asymptotics, and Open Problems -/

section ExponentComparisonAndProblems

/-- For every integer `n ≥ 6`, `((n : ℝ) - 1) / ((n : ℝ) - 2) < ((n : ℝ) - 2) ^ (1 / (n : ℝ))`.
-/
theorem sub_one_div_sub_two_lt_rpow_one_div {n : ℕ} (hn : 6 ≤ n) :
    ((n : ℝ) - 1) / ((n : ℝ) - 2) < ((n : ℝ) - 2) ^ (1 / (n : ℝ)) := by
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hratio_pos : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) - 2) := div_pos (by linarith) hm_pos
  have hpow_lt : (((n : ℝ) - 1) / ((n : ℝ) - 2)) ^ n < (n : ℝ) - 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn7
    · norm_num
    · have hn7_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn7
      have hm5 : (5 : ℝ) ≤ (n : ℝ) - 2 := by linarith
      have h1 : ((n : ℝ) - 1) / ((n : ℝ) - 2) ≤ Real.exp (1 / ((n : ℝ) - 2)) := by
        have heq : ((n : ℝ) - 1) / ((n : ℝ) - 2) = 1 / ((n : ℝ) - 2) + 1 := by
          field_simp [hm_pos.ne']; ring
        rw [heq]
        exact Real.add_one_le_exp (1 / ((n : ℝ) - 2))
      have h2 : (((n : ℝ) - 1) / ((n : ℝ) - 2)) ^ n ≤ Real.exp (7 / 5) := by
        calc (((n : ℝ) - 1) / ((n : ℝ) - 2)) ^ n
            ≤ (Real.exp (1 / ((n : ℝ) - 2))) ^ n := pow_le_pow_left₀ hratio_pos.le h1 n
          _ = Real.exp ((n : ℝ) / ((n : ℝ) - 2)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (7 / 5) := Real.exp_le_exp.mpr (by
              rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith)
      have h6 : (Real.exp (7 / 5)) ^ 5 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h7 : (Real.exp 1) ^ 7 < (5 : ℝ) ^ 5 := by
        have hlt7 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 7 ≠ 0)
        linarith [show (3 : ℝ) ^ 7 < (5 : ℝ) ^ 5 by norm_num]
      have hpow5_lt : ((((n : ℝ) - 1) / ((n : ℝ) - 2)) ^ n) ^ 5 < ((n : ℝ) - 2) ^ 5 :=
        (pow_le_pow_left₀ (by positivity) h2 5).trans_lt <|
          h6.symm ▸ h7.trans_le (pow_le_pow_left₀ (by norm_num) hm5 5)
      exact lt_of_pow_lt_pow_left₀ 5 hm_pos.le hpow5_lt
  have hrpow_eq : (((n : ℝ) - 2) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) - 2 := by
    rw [← Real.rpow_natCast (((n : ℝ) - 2) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul hm_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hm_pos.le _) (by rwa [hrpow_eq])

/-- For every integer `n ≥ 6`, `Real.logb (n - 2) ((n - 1) / (n - 2)) < 1 / n`. -/
theorem logb_sub_one_lt_inv {n : ℕ} (hn : 6 ≤ n) :
    Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2)) < 1 / (n : ℝ) := by
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hb_gt1 : (1 : ℝ) < (n : ℝ) - 2 := by linarith
  have hratio_pos : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) - 2) := div_pos (by linarith) hm_pos
  have hlt_rpow := sub_one_div_sub_two_lt_rpow_one_div hn
  calc Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2))
      < Real.logb ((n : ℝ) - 2) (((n : ℝ) - 2) ^ (1 / (n : ℝ))) :=
        Real.logb_lt_logb hb_gt1 hratio_pos hlt_rpow
    _ = 1 / (n : ℝ) := Real.logb_rpow hm_pos hb_gt1.ne'

/-- Uniform upper bound for the `1 / n` base power: `((n : ℝ) - 2) ^ (1 / (n : ℝ)) < 2` for every
integer `n ≥ 3`. -/
theorem rpow_one_div_sub_two_lt_two {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 2) ^ (1 / (n : ℝ)) < 2 := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hlt_pow : (n : ℝ) - 2 < (2 : ℝ) ^ n := by
    have hnat : n < 2 ^ n := Nat.lt_two_pow_self
    have hreal : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hnat
    linarith
  have hrpow_eq : (((n : ℝ) - 2) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) - 2 := by
    rw [← Real.rpow_natCast (((n : ℝ) - 2) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul hm_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  exact lt_of_pow_lt_pow_left₀ n (by norm_num) (by rwa [hrpow_eq])

/-- Refutation of the asymptotic claim that `(n - 2) ^ (1 / n)` diverges to `∞`. -/
theorem not_tendsto_atTop_rpow_one_div_sub_two :
    ¬ Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) ^ (1 / (n : ℝ))) Filter.atTop Filter.atTop := by
  intro ht
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N, hN⟩ := ht 2
  have hge := hN (max N 3) (le_max_left _ _)
  have hlt := rpow_one_div_sub_two_lt_two (le_max_right N 3)
  linarith

/-- Sharp repair of the `1 / n` asymptotic limit: `(n - 2) ^ (1 / n) → 1` as `n → ∞`. -/
theorem tendsto_rpow_one_div_sub_two :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨max N 4, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn4
  have hm_ge1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn_gt : 4 / ε ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
  have hmul_gt : 4 < (n : ℝ) * ε ^ 2 := by rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at hn_gt
  have hbinom : (n.choose 2 : ℝ) * ε ^ 2 ≤ (1 + ε) ^ n := by
    have hsum : (ε + 1) ^ n =
        ∑ k ∈ Finset.range (n + 1), ε ^ k * 1 ^ (n - k) * (n.choose k : ℝ) :=
      add_pow ε 1 n
    have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun k ↦ ε ^ k * 1 ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) hmem
    rw [one_pow, mul_one, mul_comm (ε ^ 2)] at hsingle
    rwa [add_comm 1 ε, hsum]
  have hchoose_real : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    linarith
  have hpow_gt : (n : ℝ) - 2 < (1 + ε) ^ n := by
    have hstep : 2 * ((n : ℝ) - 1) < (n.choose 2 : ℝ) * ε ^ 2 := by
      rw [hchoose_real]
      have hdiv : ((n : ℝ) - 1) / 2 > 0 := by linarith
      have := mul_lt_mul_of_pos_right hmul_gt hdiv
      linarith
    linarith
  have hrpow_eq : (((n : ℝ) - 2) ^ (1 / (n : ℝ))) ^ n = (n : ℝ) - 2 := by
    rw [← Real.rpow_natCast (((n : ℝ) - 2) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul hm_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hrpow_lt : ((n : ℝ) - 2) ^ (1 / (n : ℝ)) < 1 + ε :=
    lt_of_pow_lt_pow_left₀ n (by linarith) (by rwa [hrpow_eq])
  have hrpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) - 2) ^ (1 / (n : ℝ)) :=
    Real.one_le_rpow hm_ge1 (by positivity)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrpow_ge1)]
  linarith

/-- Asymptotic limit for the logarithmic threshold exponent:
`((n : ℝ) - 2) ^ Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2)) → 1` as `n → ∞`. -/
theorem tendsto_rpow_logb_sub_one :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) - 2) ^ Real.logb ((n : ℝ) - 2) (((n : ℝ) - 1) / ((n : ℝ) - 2)))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) - 2)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) - 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      refine Filter.eventually_atTop.mpr ⟨Nat.ceil (b + 2), fun n hn ↦ ?_⟩
      have : b + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      linarith
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.add hinv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hb_ne1 : (n : ℝ) - 2 ≠ 1 := by linarith
  have hratio_pos : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) - 2) := div_pos (by linarith) hm_pos
  rw [Real.rpow_logb hm_pos hb_ne1 hratio_pos]
  field_simp [hm_pos.ne']
  ring

/-- Open problem asking whether for `f(n) = 1 / n` (`n ≥ 4`), antiregular graphs maximize
`sigmaTotalPowerIrregularity (1 / n)`. -/
def ProblemOneOverN : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      H.IsAntiregular →
        G.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤ H.sigmaTotalPowerIrregularity (1 / (n : ℝ))

/-- Definitional unfolding of `ProblemOneOverN`. -/
theorem problemOneOverN_def :
    ProblemOneOverN =
      (∀ (n : ℕ), 4 ≤ n →
        ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
          H.IsAntiregular →
            G.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
              H.sigmaTotalPowerIrregularity (1 / (n : ℝ))) := rfl

/-- Logical characterization of `ProblemOneOverN`. -/
@[simp, grind =]
theorem problemOneOverN_iff :
    ProblemOneOverN ↔
      (∀ (n : ℕ), 4 ≤ n →
        ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
          H.IsAntiregular →
            G.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
              H.sigmaTotalPowerIrregularity (1 / (n : ℝ))) := Iff.rfl

/-- Constant-exponent specialization for `c : ℝ`: for all `n ≥ 4`, antiregular graphs maximize
`sigmaTotalPowerIrregularity c`. -/
def ProblemConstC (c : ℝ) : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      H.IsAntiregular → G.sigmaTotalPowerIrregularity c ≤ H.sigmaTotalPowerIrregularity c

/-- Definitional unfolding of `ProblemConstC`. -/
theorem problemConstC_def (c : ℝ) :
    ProblemConstC c =
      (∀ (n : ℕ), 4 ≤ n →
        ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
          H.IsAntiregular →
            G.sigmaTotalPowerIrregularity c ≤ H.sigmaTotalPowerIrregularity c) := rfl

/-- Logical characterization of `ProblemConstC`. -/
@[simp, grind =]
theorem problemConstC_iff (c : ℝ) :
    ProblemConstC c ↔
      (∀ (n : ℕ), 4 ≤ n →
        ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
          H.IsAntiregular →
            G.sigmaTotalPowerIrregularity c ≤ H.sigmaTotalPowerIrregularity c) := Iff.rfl

/-- Open problem asking whether `ProblemConstC c` holds for all `c ∈ (0, 1)`. -/
def ProblemConstCAll : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ProblemConstC c

/-- Definitional unfolding of `ProblemConstCAll`. -/
theorem problemConstCAll_def :
    ProblemConstCAll = (∀ c : ℝ, 0 < c → c < 1 → ProblemConstC c) := rfl

/-- Logical characterization of `ProblemConstCAll`. -/
@[simp, grind =]
theorem problemConstCAll_iff :
    ProblemConstCAll ↔ (∀ c : ℝ, 0 < c → c < 1 → ProblemConstC c) := Iff.rfl

/-- Verification of the `1 / n` extremality statement at `n = 4`: since `1 / 4 < log_2 (5 / 4)`,
antiregular graphs on `Fin 4` maximize `sigmaTotalPowerIrregularity (1 / 4)`. -/
theorem problemOneOverN_fin_four :
    (1 / 4 : ℝ) < Real.logb 2 (5 / 4) ∧
      ∀ (G H : SimpleGraph (Fin 4)) [DecidableRel G.Adj] [DecidableRel H.Adj],
        H.IsAntiregular →
          G.sigmaTotalPowerIrregularity (1 / 4) ≤ H.sigmaTotalPowerIrregularity (1 / 4) := by
  have hlt_rpow : (2 : ℝ) ^ (1 / 4 : ℝ) < 5 / 4 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    have heq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [heq]; norm_num
  have hlog : (1 / 4 : ℝ) < Real.logb 2 (5 / 4) := by
    calc (1 / 4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 / 4 : ℝ)) :=
          (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ < Real.logb 2 (5 / 4) :=
          Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hlt_rpow
  have hbound : (1 / 4 : ℝ) ≤
      Real.logb ((4 : ℝ) - 2) (((4 : ℝ) ^ 2 - (4 : ℝ) - 2) / ((4 : ℝ) ^ 2 - (4 : ℝ) - 4)) := by
    have heq : (((4 : ℝ) ^ 2 - (4 : ℝ) - 2) / ((4 : ℝ) ^ 2 - (4 : ℝ) - 4)) = 5 / 4 := by norm_num
    rw [show (4 : ℝ) - 2 = 2 by norm_num, heq]
    exact hlog.le
  refine ⟨hlog, fun G H _ _ hH ↦ ?_⟩
  exact (thm_gr_bin (n := 4) (by omega) (by norm_num) hbound (Fintype.card_fin 4) H).mpr hH G

end ExponentComparisonAndProblems

end Papers.arxiv_2411_01530
