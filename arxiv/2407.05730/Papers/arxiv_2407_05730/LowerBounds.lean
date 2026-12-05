module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan van den Heuvel and Xinyi Xu, "Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture",
arXiv:2407.05730 (v1), https://arxiv.org/abs/2407.05730v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs
public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Kneser
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kneser Splitting Lower Bounds, Small-Remainder Exactness, and Symmetric Multi-Colorability

This module formalizes the Kneser homomorphism equivalences, lower-bound comparisons,
small-remainder exactness results, ground-set splitting bounds, and symmetric multi-colorability
classification from Jan van den Heuvel and Xinyi Xu, *Multi-Colouring of Kneser Graphs: Notes on
Stahl's Conjecture* (`arXiv:2407.05730v1`), under standard Lean axioms:

1. **Multi-colorability implication equivalences and ordinary coloring contrast**: equivalence
   between universal `(n, k) → (n', k')` multi-colorability preservation (across finite graphs and
   across arbitrary graphs) and `(kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n'`, contrasted
   with ordinary `n`-colorability (`n ≤ n'` and `n = n'`).
2. **Comparison with Stahl's 1998 lower bound**: strict improvement of the fractional ceiling bound
   `(q * n : ℤ) - 2 * r - ⌊(r * (n - 2 * k) : ℚ) / k⌋` over
   `(q * n : ℤ) - 2 * r - (k ^ 2 - 3 * k + 4)` for all `n ≤ k ^ 2 + 2`, together with equality
   sharpness at `(n, k, r) = (12, 3, 2)`.
3. **Small-remainder exactness of Stahl's conjecture**: exact identity
   `(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r` whenever
   `r ≤ k - 1` and `(r : ℚ) ≤ (k : ℚ) / (n - 2 * k : ℕ)` for `2 * k + 1 ≤ n` (with `r ≤ k - 1`
   automatic for `2 * k + 2 ≤ n`), together with the Petersen-graph boundary witness at
   `(n, k, r, q) = (5, 2, 2, 2)`.
4. **Dominance over Osztényi's lower bound**: proof that the fractional ceiling bound is always at
   least as strong as Osztényi's parameter bound `(q * n : ℤ) - l * r - c + 1`, unconditional
   deduction of Osztényi's Kneser lower bound, and strict-improvement benchmarks at
   `(n, k, r) = (137, 56, 31)` and `(n, k, r) = (145, 30, 17)`.
5. **Ground-set splitting lower bounds and `[2k, 4k)` optimality**: superadditivity of Kneser
   multi-chromatic numbers under ground-set partitions, the three-regime index splitting bound,
   the `[2 * k, 4 * k)` splitting lower bound, existence of an optimal `[2 * k, 4 * k)` refinement
   dominating any partition bound, and concrete splitting benchmarks (`n = t * (2 * k + 1)`,
   `(76, 7, 4)`, and `(79, 10, 6)`).
6. **Symmetric multi-colorability equivalence**: complete characterization of pairs `(n, k)` and
   `(n', k')` (`2 * k ≤ n`, `2 * k' ≤ n'`) defining identical classes of multi-colorable graphs:
   `(n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k')`.

## Main declarations

- **Question equivalences & standard coloring contrast**:
  `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le`,
  `Papers.arxiv_2407_05730.forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le`,
  `Papers.arxiv_2407_05730.forall_finite_colorable_imp_iff_le`,
  `Papers.arxiv_2407_05730.forall_finite_colorable_iff_iff_eq`.
- **Stahl (1998) comparison**:
  `Papers.arxiv_2407_05730.stahl1998_bound_lt_thm_main_bound`,
  `Papers.arxiv_2407_05730.stahl1998_bound_lt_multiChromaticNumber_kneserGraph`,
  `Papers.arxiv_2407_05730.stahl1998_bound_eq_thm_main_bound_at_twelve_three_two`.
- **Small-remainder exactness & boundary witness**:
  `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div`,
  `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div_of_two_mul_add_two_le`,
  `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_fin_five_two_erratum`.
- **Osztényi dominance & benchmarks**:
  `Papers.arxiv_2407_05730.osztenyi_bound_le_thm_main_bound`,
  `Papers.arxiv_2407_05730.osztenyi_multiChromaticNumber_kneserGraph_ge`,
  `Papers.arxiv_2407_05730.osztenyi_comparison_example_137_56_31`,
  `Papers.arxiv_2407_05730.osztenyi_comparison_example_145_30_17`.
- **Ground-set splitting**:
  `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_split_add_le`,
  `Papers.arxiv_2407_05730.sum_multiChromaticNumber_kneserGraph_le`,
  `Papers.arxiv_2407_05730.split_index_lower_bound_kneserGraph`,
  `Papers.arxiv_2407_05730.split_lower_bound_kneserGraph`,
  `Papers.arxiv_2407_05730.split_lower_bound_kneserGraph_nat`,
  `Papers.arxiv_2407_05730.exists_optimal_split_in_two_mul_four_mul`,
  `Papers.arxiv_2407_05730.split_example_mul_two_mul_add_one`,
  `Papers.arxiv_2407_05730.split_example_76_7_4`,
  `Papers.arxiv_2407_05730.split_example_79_10_6`.
- **Symmetric multi-colorability classification**:
  `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_iff`,
  `Papers.arxiv_2407_05730.forall_multiColorable_iff_iff`.

## Source correspondence

- `intro.tex`:
  - Questions 1.1 & 1.2, lines 18–37:
    `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le`,
    `Papers.arxiv_2407_05730.forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le`,
    `Papers.arxiv_2407_05730.forall_finite_colorable_imp_iff_le`.
  - Theorem 1.6, lines 80–89:
    `Papers.arxiv_2407_05730.split_lower_bound_kneserGraph`,
    `Papers.arxiv_2407_05730.split_lower_bound_kneserGraph_nat`,
    `Papers.arxiv_2407_05730.split_example_mul_two_mul_add_one`.
  - Theorem 1.7, lines 94–96:
    `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div`,
    `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div_of_two_mul_add_two_le`,
    `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_fin_five_two_erratum`.
- `previous_work.tex`:
  - Eq. (2), lines 83–87:
    `Papers.arxiv_2407_05730.stahl1998_bound_lt_thm_main_bound`,
    `Papers.arxiv_2407_05730.stahl1998_bound_lt_multiChromaticNumber_kneserGraph`,
    `Papers.arxiv_2407_05730.stahl1998_bound_eq_thm_main_bound_at_twelve_three_two`.
- `proof2.tex`:
  - Subsection 3.1, lines 9–19:
    `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div`.
  - Theorem 3.1, lines 23–45:
    `Papers.arxiv_2407_05730.osztenyi_bound_le_thm_main_bound`,
    `Papers.arxiv_2407_05730.osztenyi_multiChromaticNumber_kneserGraph_ge`,
    `Papers.arxiv_2407_05730.osztenyi_comparison_example_137_56_31`,
    `Papers.arxiv_2407_05730.osztenyi_comparison_example_145_30_17`.
  - Lemma 3.2, lines 49–108:
    `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_split_add_le`,
    `Papers.arxiv_2407_05730.sum_multiChromaticNumber_kneserGraph_le`,
    `Papers.arxiv_2407_05730.split_index_lower_bound_kneserGraph`,
    `Papers.arxiv_2407_05730.exists_optimal_split_in_two_mul_four_mul`,
    `Papers.arxiv_2407_05730.split_example_76_7_4`,
    `Papers.arxiv_2407_05730.split_example_79_10_6`.
- `conclusion.tex`:
  - line 19 & Theorem 4.1, lines 23–45:
    `Papers.arxiv_2407_05730.forall_finite_colorable_iff_iff_eq`,
    `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_iff`,
    `Papers.arxiv_2407_05730.forall_multiColorable_iff_iff`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2407_05730

/-! ### 1. Multi-Colorability Question Equivalence and Standard Coloring Contrast -/

section QuestionsAndContrast

private def uliftGraph.{u} {V : Type} (G : SimpleGraph V) : SimpleGraph (ULift.{u} V) where
  Adj x y := G.Adj x.down y.down
  symm.symm _ _ h := G.adj_symm h
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.down h⟩

private def uliftGraphIso.{u} {V : Type} (G : SimpleGraph V) : G ≃g uliftGraph.{u} G where
  toEquiv := Equiv.ulift.symm
  map_rel_iff' := Iff.rfl

/-- For `1 ≤ k`, every finite `(n, k)`-colorable simple graph is `(n', k')`-colorable if and only
if `(kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n'`. -/
theorem forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le
    {n k n' k' : ℕ} (hk : 1 ≤ k) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.MultiColorable n k → G.MultiColorable n' k') ↔
      (kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n' := by
  constructor
  · intro h
    exact multiChromaticNumber_le
      (h {s : Finset (Fin n) // s.card = k} (kneserGraph (Fin n) k)
        (kneserGraph_multiColorable_self n k))
  · intro hle V _ G hG
    obtain ⟨f⟩ := (multiColorable_iff_nonempty_hom_kneserGraph hk).mp hG
    exact (multiChromaticNumber_le_iff.mp hle).of_hom f

universe u in
/-- Universe-polymorphic Kneser universality equivalence: for `1 ≤ k`, every `(n, k)`-colorable
simple graph on any vertex type in `Type u` is `(n', k')`-colorable if and only if
`(kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n'`. -/
theorem forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le
    {n k n' k' : ℕ} (hk : 1 ≤ k) :
    (∀ ⦃V : Type u⦄ (G : SimpleGraph V),
      G.MultiColorable n k → G.MultiColorable n' k') ↔
      (kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n' := by
  constructor
  · intro h
    let e := uliftGraphIso.{u} (kneserGraph (Fin n) k)
    have hself : (uliftGraph.{u} (kneserGraph (Fin n) k)).MultiColorable n k :=
      e.multiColorable_iff.mp (kneserGraph_multiColorable_self n k)
    exact multiChromaticNumber_le (e.multiColorable_iff.mpr (h _ hself))
  · intro hle V G hG
    obtain ⟨f⟩ := (multiColorable_iff_nonempty_hom_kneserGraph hk).mp hG
    exact (multiChromaticNumber_le_iff.mp hle).of_hom f

/-- Every finite `n`-colorable simple graph is `n'`-colorable if and only if `n ≤ n'`. -/
theorem forall_finite_colorable_imp_iff_le {n n' : ℕ} :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Colorable n → G.Colorable n') ↔ n ≤ n' := by
  constructor
  · intro h
    obtain ⟨c⟩ := h (Fin n) (⊤ : SimpleGraph (Fin n)) ⟨Coloring.mk id fun hne ↦ hne⟩
    have hinj : Function.Injective c := fun _ _ hij ↦ by by_contra hne; exact c.valid hne hij
    simpa using Fintype.card_le_of_injective c hinj
  · intro hle V _ G hG; exact hG.mono hle

/-- Every finite simple graph is `n`-colorable iff `n'`-colorable precisely when `n = n'`. -/
theorem forall_finite_colorable_iff_iff_eq {n n' : ℕ} :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Colorable n ↔ G.Colorable n') ↔ n = n' :=
  ⟨fun h ↦ le_antisymm
    (forall_finite_colorable_imp_iff_le.mp fun V _ G hc ↦ (h V G).mp hc)
    (forall_finite_colorable_imp_iff_le.mp fun V _ G hc ↦ (h V G).mpr hc),
    by rintro rfl _ _ _; rfl⟩

end QuestionsAndContrast

/-! ### 2. Comparison with Stahl's 1998 General Lower Bound -/

section Stahl1998Comparison

/-- Whenever `1 ≤ k`, `n ≤ k ^ 2 + 2`, and `r ≤ k - 1`, the floor-deficit lower bound
`(q * n : ℤ) - 2 * r - ⌊((r * (n - 2 * k) : ℚ) / k)⌋` strictly exceeds Stahl's 1998 polynomial
lower bound `(q * n : ℤ) - 2 * r - ((k : ℤ) ^ 2 - 3 * k + 4)`. -/
theorem stahl1998_bound_lt_thm_main_bound {n k q r : ℕ} (hk : 1 ≤ k) (hn_le : n ≤ k ^ 2 + 2)
    (hr : r ≤ k - 1) :
    (q * n : ℤ) - 2 * r - ((k : ℤ) ^ 2 - 3 * k + 4) <
      (q * n : ℤ) - 2 * r - ⌊((r * (n - 2 * k) : ℚ) / k)⌋ := by
  suffices hfl : ⌊((r * (n - 2 * k) : ℚ) / k)⌋ < (k : ℤ) ^ 2 - 3 * k + 4 by linarith
  rw [Int.floor_lt]
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
  rw [div_lt_iff₀ hk_pos]
  have hr1 : r + 1 ≤ k := by omega
  have hr_q : (r : ℚ) + 1 ≤ k := by exact_mod_cast hr1
  have hn_q : (n : ℚ) ≤ (k : ℚ) ^ 2 + 2 := by exact_mod_cast hn_le
  have hr_nonneg : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  have hk_quad : (0 : ℚ) ≤ (k : ℚ) ^ 2 + 2 - 2 * k := by
    have hsq : (0 : ℚ) ≤ ((k : ℚ) - 1) ^ 2 := sq_nonneg ((k : ℚ) - 1)
    linarith
  have hmul1 : (r : ℚ) * ((n : ℚ) - 2 * k) ≤ (r : ℚ) * ((k : ℚ) ^ 2 + 2 - 2 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) hr_nonneg
  have hmul2 : (r : ℚ) * ((k : ℚ) ^ 2 + 2 - 2 * k) ≤
      ((k : ℚ) - 1) * ((k : ℚ) ^ 2 + 2 - 2 * k) :=
    mul_le_mul_of_nonneg_right (by linarith) hk_quad
  push_cast
  linarith [show ((k : ℚ) ^ 2 - 3 * k + 4) * k - ((k : ℚ) - 1) * ((k : ℚ) ^ 2 + 2 - 2 * k) = 2 by
    ring]

/-- For `1 ≤ k`, `2 * k ≤ n ≤ k ^ 2 + 2`, `1 ≤ q`, and `r ≤ k - 1`, the `(q * k - r)`-th
multi-chromatic number of `kneserGraph (Fin n) k` strictly exceeds Stahl's 1998 bound
`(q * n : ℤ) - 2 * r - ((k : ℤ) ^ 2 - 3 * k + 4)`. -/
theorem stahl1998_bound_lt_multiChromaticNumber_kneserGraph {n k q r : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) (hn_le : n ≤ k ^ 2 + 2) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    (q * n : ℤ) - 2 * r - ((k : ℤ) ^ 2 - 3 * k + 4) <
      ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) := by
  obtain ⟨hceil, h1, h2⟩ := ceil_div_le_multiChromaticNumber_kneserGraph_int hk hn hq hr
  have hlt := stahl1998_bound_lt_thm_main_bound (q := q) hk hn_le hr
  linarith

/-- Sharpness of `n ≤ k ^ 2 + 2` in `stahl1998_bound_lt_thm_main_bound`: at
`(n, k, r) = (12, 3, 2)` (`n = k ^ 2 + 3`), both lower bounds coincide at `12 * q - 8`. -/
theorem stahl1998_bound_eq_thm_main_bound_at_twelve_three_two (q : ℕ) :
    12 = 3 ^ 2 + 3 ∧
      (q * 12 : ℤ) - 2 * 2 - ((3 : ℤ) ^ 2 - 3 * 3 + 4) =
        (q * 12 : ℤ) - 2 * 2 - ⌊((2 * (12 - 2 * 3) : ℚ) / 3)⌋ := by
  refine ⟨by norm_num, ?_⟩
  have hfl : ⌊((2 * (12 - 2 * 3) : ℚ) / 3)⌋ = 4 := by norm_num
  rw [hfl]; ring

end Stahl1998Comparison

/-! ### 3. Small-Remainder Exactness and Petersen-Graph Boundary Witness -/

section SmallRemainderExactness

/-- **Small-remainder exactness for Kneser multi-coloring**: for `1 ≤ k`, `2 * k + 1 ≤ n`,
`r ≤ k - 1`, `(r : ℚ) ≤ (k : ℚ) / (n - 2 * k : ℕ)`, and `1 ≤ q`,
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_eq_of_le_div {n k r q : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hr : r ≤ k - 1) (hr_div : (r : ℚ) ≤ (k : ℚ) / (n - 2 * k : ℕ))
    (hq : 1 ≤ q) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
  refine le_antisymm (multiChromaticNumber_kneserGraph_le hk (by omega) hq hr) ?_
  have hd_pos : (0 : ℚ) < (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hmul_q : (r : ℚ) * (n - 2 * k : ℕ) ≤ k := (le_div_iff₀ hd_pos).mp hr_div
  have hmul_le : r * (n - 2 * k) ≤ k := by exact_mod_cast hmul_q
  rcases lt_or_eq_of_le hmul_le with hlt | heq
  · have hlow := sub_div_le_multiChromaticNumber_kneserGraph (n := n) hk (by omega) hq hr
    have hrn : r * n = r * (n - 2 * k) + 2 * r * k := by
      calc r * n = r * (n - 2 * k + 2 * k) := by rw [show n - 2 * k + 2 * k = n by omega]
        _ = r * (n - 2 * k) + 2 * r * k := by ring
    have hdiv : r * n / k = 2 * r := by
      rw [hrn, Nat.add_mul_div_right _ _ hk, Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]
    rwa [hdiv] at hlow
  · set m := (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at heq; omega
    have hqk : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
    have hqn : 2 * (q * k) ≤ q * n := by
      calc 2 * (q * k) = q * (2 * k) := by ring
        _ ≤ q * n := Nat.mul_le_mul_left q (by omega)
    have hk'_pos : 1 ≤ q * k - r := by omega
    have hrn : r * n = (2 * r + 1) * k := by
      calc r * n = r * (n - 2 * k + 2 * k) := by rw [show n - 2 * k + 2 * k = n by omega]
        _ = r * (n - 2 * k) + 2 * r * k := by ring
        _ = (2 * r + 1) * k := by rw [heq]; ring
    have hk'n : (q * k - r) * n = (q * n - 2 * r - 1) * k := by
      rw [Nat.sub_mul, hrn, show q * k * n = q * n * k by ring,
        ← Nat.sub_mul (q * n) (2 * r + 1) k]
      congr 1
    have hmul_m := mul_le_multiChromaticNumber_kneserGraph_mul (n := n) hk (by omega) (q * k - r)
    rw [hk'n] at hmul_m
    have hm_ge : q * n - 2 * r - 1 ≤ m := Nat.le_of_mul_le_mul_right hmul_m hk
    have hnot_dvd : ¬ k ∣ q * k - r := fun hdvd ↦ by
      have hr_eq : (q * k - r) + r = k * q := by rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
      have hkr : k ≤ r := Nat.le_of_dvd hr_pos ((Nat.dvd_add_right hdvd).mp ⟨q, hr_eq⟩)
      omega
    have hm_ne : m ≠ q * n - 2 * r - 1 := fun hm_eq ↦ hnot_dvd <|
      (multiChromaticNumber_kneserGraph_mul_eq_iff_dvd hk hn hk'_pos).mp
        (by change m * k = (q * k - r) * n; rw [hm_eq, hk'n])
    omega

/-- When `2 * k + 2 ≤ n` and `1 ≤ k`, the inequality `(r : ℚ) ≤ (k : ℚ) / (n - 2 * k : ℕ)`
automatically implies `r ≤ k - 1`, yielding
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r` for all `1 ≤ q`. -/
theorem multiChromaticNumber_kneserGraph_eq_of_le_div_of_two_mul_add_two_le {n k r q : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (hr_div : (r : ℚ) ≤ (k : ℚ) / (n - 2 * k : ℕ))
    (hq : 1 ≤ q) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
  have hd_pos : (0 : ℚ) < (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hmul_q : (r : ℚ) * (n - 2 * k : ℕ) ≤ k := (le_div_iff₀ hd_pos).mp hr_div
  have hmul_le : r * (n - 2 * k) ≤ k := by exact_mod_cast hmul_q
  have hr2 : r * 2 ≤ r * (n - 2 * k) := Nat.mul_le_mul_left r (by omega)
  exact multiChromaticNumber_kneserGraph_eq_of_le_div hk (by omega) (by omega) hr_div hq

/-- Boundary counterexample on the Petersen graph `kneserGraph (Fin 5) 2` at `(n, k, r, q) =
(5, 2, 2, 2)` when `r ≤ k - 1` is omitted: `2 * 2 + 1 ≤ 5`, `3 ≤ 2 * 2 + 1`,
`0 ≤ (2 : ℚ) ≤ (2 : ℚ) / (5 - 2 * 2 : ℕ)`, `1 ≤ 2`, and `1 ≤ 2 * 2 - 2`, while
`(kneserGraph (Fin 5) 2).multiChromaticNumber (2 * 2 - 2) = 5 ≠ 2 * 5 - 2 * 2`. -/
theorem multiChromaticNumber_kneserGraph_fin_five_two_erratum :
    2 * 2 + 1 ≤ 5 ∧
      3 ≤ 2 * 2 + 1 ∧
      (0 : ℚ) ≤ (2 : ℚ) ∧
      (2 : ℚ) ≤ (2 : ℚ) / (5 - 2 * 2 : ℕ) ∧
      1 ≤ 2 ∧
      1 ≤ 2 * 2 - 2 ∧
      (kneserGraph (Fin 5) 2).multiChromaticNumber (2 * 2 - 2) = 5 ∧
      (kneserGraph (Fin 5) 2).multiChromaticNumber (2 * 2 - 2) ≠ 2 * 5 - 2 * 2 := by
  have hval : (kneserGraph (Fin 5) 2).multiChromaticNumber (2 * 2 - 2) = 5 := by
    simpa using multiChromaticNumber_kneserGraph_mul (n := 5) (k := 2) (q := 1)
      (by omega) (by omega) (by omega)
  refine ⟨by omega, by omega, by norm_num, by norm_num, by omega, by omega, hval, ?_⟩
  rw [hval]
  omega

end SmallRemainderExactness

/-! ### 4. Osztényi's Lower Bound and Dominance by the Fractional Ceiling Bound -/

section OsztenyiComparison

/-- Dominance of the fractional ceiling bound over Osztényi's parameter bound: for `2 ≤ k`,
`2 ≤ l`, `l * k < n < 2 * l * k`, `1 ≤ c`, and
`((l * r : ℤ) - 1 : ℚ) / (⌈((l * k : ℚ) / (n - l * k : ℕ))⌉ - 1) < (c : ℚ)`, one has
`(q * n : ℤ) - l * r - c + 1 ≤ (q * n : ℤ) - 2 * r - ⌊((r * (n - 2 * k) : ℚ) / k)⌋`. -/
theorem osztenyi_bound_le_thm_main_bound {n k l q r c : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hlk : l * k < n) (hn2 : n < 2 * l * k) (hc : 1 ≤ c)
    (hc_gt : ((l * r : ℤ) - 1 : ℚ) / (⌈((l * k : ℚ) / (n - l * k : ℕ))⌉ - 1) < (c : ℚ)) :
    (q * n : ℤ) - l * r - c + 1 ≤
      (q * n : ℤ) - 2 * r - ⌊((r * (n - 2 * k) : ℚ) / k)⌋ := by
  set d : ℕ := n - l * k
  set x : ℚ := (l * k : ℚ) / (d : ℕ)
  set M : ℤ := ⌈x⌉
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hk
  have hl_pos : (0 : ℚ) < l := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hl
  have hd_lt_lk : d < l * k := by
    have : 2 * l * k = l * k + l * k := by ring
    omega
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hx_gt_one : (1 : ℚ) < x := (one_lt_div hd_pos).mpr (by exact_mod_cast hd_lt_lk)
  have hM_gt_one : (1 : ℤ) < M := Int.lt_ceil.mpr (by exact_mod_cast hx_gt_one)
  have hM1_pos : (0 : ℚ) < (M : ℚ) - 1 := by
    have : (1 : ℚ) < M := by exact_mod_cast hM_gt_one
    linarith
  have hmul_M_int : (l * r : ℤ) - 1 < (c : ℤ) * (M - 1) := by
    exact_mod_cast (div_lt_iff₀ hM1_pos).mp hc_gt
  have hlr_le : ((l : ℚ) * r) ≤ (c : ℚ) * ((M : ℚ) - 1) := by
    exact_mod_cast (by omega : (l * r : ℤ) ≤ (c : ℤ) * (M - 1))
  have hM1_lt_x : (M : ℚ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
  have hlr_lt_cx : ((l : ℚ) * r) < (c : ℚ) * x :=
    lt_of_le_of_lt hlr_le (mul_lt_mul_of_pos_left hM1_lt_x (by exact_mod_cast hc))
  have hrd_lt_ck : (r : ℚ) * d < (c : ℚ) * k := by
    have h1 : (l : ℚ) * r * d < (c : ℚ) * (l * k) := (lt_div_iff₀ hd_pos).mp <| by
      simpa [x, mul_div_assoc] using hlr_lt_cx
    exact lt_of_mul_lt_mul_left (a := (l : ℚ))
      (by linarith [show (l : ℚ) * ((r : ℚ) * d) = (l : ℚ) * r * d by ring,
            show (l : ℚ) * ((c : ℚ) * k) = (c : ℚ) * (l * k) by ring]) (le_of_lt hl_pos)
  have hfl_lk : ⌊((r * (d : ℚ)) / k)⌋ ≤ (c : ℤ) - 1 := by
    have hlt : ⌊((r * (d : ℚ)) / k)⌋ < (c : ℤ) := by
      rw [Int.floor_lt, div_lt_iff₀ hk_pos]; exact_mod_cast hrd_lt_ck
    omega
  have hn_eq : (n : ℚ) - 2 * k = ((l : ℚ) - 2) * k + d := by
    have hsub_q : (d : ℚ) + (l : ℚ) * k = n := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt hlk)
    linarith
  have hfl_split : ⌊((r * (n - 2 * k) : ℚ) / k)⌋ =
      (((l : ℤ) - 2) * r) + ⌊((r * (d : ℚ)) / k)⌋ := by
    have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    have hsplit_q : ((r * (n - 2 * k) : ℚ) / k) =
        ((((l : ℤ) - 2) * (r : ℤ) : ℤ) : ℚ) + ((r * (d : ℚ)) / k) := by
      rw [hn_eq]; push_cast; field_simp
    rw [hsplit_q, Int.floor_intCast_add]
  linarith

/-- **Osztényi's Kneser multi-coloring lower bound** (Osztényi, 2020): for `2 ≤ k`, `2 ≤ l`,
`l * k < n < 2 * l * k`, `1 ≤ q`, `r ≤ k - 1`, `1 ≤ c`, and
`((l * r : ℤ) - 1 : ℚ) / (⌈((l * k : ℚ) / (n - l * k : ℕ))⌉ - 1) < (c : ℚ)`,
`(q * n : ℤ) - l * r - c + 1 ≤ ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ)`. -/
theorem osztenyi_multiChromaticNumber_kneserGraph_ge {n k l q r c : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hlk : l * k < n) (hn2 : n < 2 * l * k) (hq : 1 ≤ q) (hr : r ≤ k - 1) (hc : 1 ≤ c)
    (hc_gt : ((l * r : ℤ) - 1 : ℚ) / (⌈((l * k : ℚ) / (n - l * k : ℕ))⌉ - 1) < (c : ℚ)) :
    (q * n : ℤ) - l * r - c + 1 ≤
      ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  have hn : 2 * k ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_right k hl) (Nat.le_of_lt hlk)
  obtain ⟨hceil, h1, h2⟩ := ceil_div_le_multiChromaticNumber_kneserGraph_int hk1 hn hq hr
  have hdom := osztenyi_bound_le_thm_main_bound (q := q) hk hl hlk hn2 hc hc_gt
  linarith

/-- Strict improvement of the fractional ceiling bound over Osztényi's bound at
`(n, k, r) = (137, 56, 31)`: `l = 2` is the unique admissible multiplier (`2 ≤ l`,
`l * 56 < 137 < 2 * l * 56`), the ceiling bound yields `(137 * q : ℤ) - 75 ≤ χ`, and every
admissible `c` (`16 ≤ c`, i.e., `15.25 < c`) yields at most
`(137 * q : ℤ) - 77 < (137 * q : ℤ) - 75`. -/
theorem osztenyi_comparison_example_137_56_31 {q : ℕ} (hq : 1 ≤ q) :
    (∀ l : ℕ, 2 ≤ l → l * 56 < 137 → 137 < 2 * l * 56 → l = 2) ∧
      (137 * (q : ℤ)) - 75 ≤
        ((kneserGraph (Fin 137) 56).multiChromaticNumber (q * 56 - 31) : ℤ) ∧
      (∀ c : ℕ, 1 ≤ c →
        (((2 * 31 : ℤ) - 1 : ℚ) / (⌈((2 * 56 : ℚ) / (137 - 2 * 56 : ℕ))⌉ - 1) < (c : ℚ) ↔
          16 ≤ c)) ∧
      (∀ c : ℕ, 16 ≤ c →
        (q * 137 : ℤ) - 2 * 31 - c + 1 ≤ (137 * (q : ℤ)) - 77 ∧
          (137 * (q : ℤ)) - 77 < (137 * (q : ℤ)) - 75) := by
  refine ⟨fun l hl h1 h2 ↦ by omega, ?_, ?_, fun c hc ↦ ⟨by omega, by omega⟩⟩
  · obtain ⟨hceil, h1, _⟩ := ceil_div_le_multiChromaticNumber_kneserGraph_int
      (n := 137) (k := 56) (q := q) (r := 31) (by omega) (by omega) hq (by omega)
    rw [h1] at hceil; norm_num at hceil; linarith
  · intro c _
    have hceil_val : ⌈((2 * 56 : ℚ) / (137 - 2 * 56 : ℕ))⌉ = 5 := by norm_num
    rw [hceil_val]
    refine ⟨fun hlt ↦ ?_, fun hc16 ↦ by linarith [show (16 : ℚ) ≤ c by exact_mod_cast hc16]⟩
    have h61 : 61 < 4 * c := by exact_mod_cast (by linarith : (61 : ℚ) < 4 * c)
    omega

/-- Strict improvement of the fractional ceiling bound over Osztényi's bound at
`(n, k, r) = (145, 30, 17)`: the admissible multipliers (`2 ≤ l`, `l * 30 < 145 < 2 * l * 30`)
are `l = 3` (`51 ≤ c`, giving at best `145 * q - 101`) and `l = 4` (`17 ≤ c`, giving at best
`145 * q - 84`), both strictly below the ceiling bound `145 * q - 82 ≤ χ`. -/
theorem osztenyi_comparison_example_145_30_17 {q : ℕ} (hq : 1 ≤ q) :
    (∀ l : ℕ, 2 ≤ l → l * 30 < 145 → 145 < 2 * l * 30 → l = 3 ∨ l = 4) ∧
      (145 * (q : ℤ)) - 82 ≤
        ((kneserGraph (Fin 145) 30).multiChromaticNumber (q * 30 - 17) : ℤ) ∧
      (∀ c : ℕ,
        (((3 * 17 : ℤ) - 1 : ℚ) / (⌈((3 * 30 : ℚ) / (145 - 3 * 30 : ℕ))⌉ - 1) < (c : ℚ) ↔
          51 ≤ c)) ∧
      (∀ c : ℕ,
        (((4 * 17 : ℤ) - 1 : ℚ) / (⌈((4 * 30 : ℚ) / (145 - 4 * 30 : ℕ))⌉ - 1) < (c : ℚ) ↔
          17 ≤ c)) ∧
      (∀ l c : ℕ, 2 ≤ l → l * 30 < 145 → 145 < 2 * l * 30 → 1 ≤ c →
        ((l * 17 : ℤ) - 1 : ℚ) / (⌈((l * 30 : ℚ) / (145 - l * 30 : ℕ))⌉ - 1) < (c : ℚ) →
        (q * 145 : ℤ) - l * 17 - c + 1 ≤ (145 * (q : ℤ)) - 84 ∧
          (145 * (q : ℤ)) - 84 < (145 * (q : ℤ)) - 82) := by
  have hc3 : ∀ c : ℕ,
      (((3 * 17 : ℤ) - 1 : ℚ) / (⌈((3 * 30 : ℚ) / (145 - 3 * 30 : ℕ))⌉ - 1) < (c : ℚ) ↔
        51 ≤ c) := fun c ↦ by
    have hceil3 : ⌈((3 * 30 : ℚ) / (145 - 3 * 30 : ℕ))⌉ = 2 := by norm_num
    rw [hceil3]
    refine ⟨fun hlt ↦ ?_, fun hc51 ↦ by linarith [show (51 : ℚ) ≤ c by exact_mod_cast hc51]⟩
    have h50 : 50 < c := by exact_mod_cast (by linarith : (50 : ℚ) < c)
    omega
  have hc4 : ∀ c : ℕ,
      (((4 * 17 : ℤ) - 1 : ℚ) / (⌈((4 * 30 : ℚ) / (145 - 4 * 30 : ℕ))⌉ - 1) < (c : ℚ) ↔
        17 ≤ c) := fun c ↦ by
    have hceil4 : ⌈((4 * 30 : ℚ) / (145 - 4 * 30 : ℕ))⌉ = 5 := by norm_num
    rw [hceil4]
    refine ⟨fun hlt ↦ ?_, fun hc17 ↦ by linarith [show (17 : ℚ) ≤ c by exact_mod_cast hc17]⟩
    have h67 : 67 < 4 * c := by exact_mod_cast (by linarith : (67 : ℚ) < 4 * c)
    omega
  refine ⟨fun l hl h1 h2 ↦ by omega, ?_, hc3, hc4, ?_⟩
  · obtain ⟨hceil, h1, _⟩ := ceil_div_le_multiChromaticNumber_kneserGraph_int
      (n := 145) (k := 30) (q := q) (r := 17) (by omega) (by omega) hq (by omega)
    rw [h1] at hceil; norm_num at hceil; linarith
  · intro l c hl h1 h2 _ hgt
    rcases (by omega : l = 3 ∨ l = 4) with rfl | rfl
    · have := (hc3 c).mp hgt; exact ⟨by omega, by omega⟩
    · have := (hc4 c).mp hgt; exact ⟨by omega, by omega⟩

end OsztenyiComparison

/-! ### 5. Ground-Set Splitting Lower Bounds, `[2k, 4k)` Optimality, and Benchmarks -/

section GroundSetSplitting

/-- Binary ground-set splitting superadditivity for Kneser multi-chromatic numbers: for `1 ≤ k`
and `m ≤ n`, adding the `k'`-th multi-chromatic numbers of `kneserGraph (Fin m) k` and
`kneserGraph (Fin (n - m)) k` is at most `(kneserGraph (Fin n) k).multiChromaticNumber k'`. -/
theorem multiChromaticNumber_kneserGraph_split_add_le {n m k k' : ℕ} (hk : 1 ≤ k) (hm : m ≤ n) :
    (kneserGraph (Fin m) k).multiChromaticNumber k' +
        (kneserGraph (Fin (n - m)) k).multiChromaticNumber k' ≤
      (kneserGraph (Fin n) k).multiChromaticNumber k' := by
  let emb₁ : Fin m ↪ Fin n := Fin.castLEEmb hm
  let emb₂ : Fin (n - m) ↪ Fin n :=
    ⟨fun j ↦ ⟨m + j.1, by omega⟩, fun a b h ↦ by
      have hv : m + a.1 = m + b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hdisj_emb : ∀ (s : {s : Finset (Fin m) // s.card = k})
      (t : {t : Finset (Fin (n - m)) // t.card = k}),
      Disjoint (kneserGraphMap emb₁ k s).1 (kneserGraphMap emb₂ k t).1 := by
    intro s t
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hx₂
    have hv : m + j.1 = i.1 := congrArg Fin.val heq
    omega
  let hom : (kneserGraph (Fin m) k).completeJoin (kneserGraph (Fin (n - m)) k) →g
      kneserGraph (Fin n) k :=
    { toFun := Sum.elim (kneserGraphMap emb₁ k) (kneserGraphMap emb₂ k)
      map_rel' := by
        rintro (s₁ | t₁) (s₂ | t₂) hadj
        · exact (kneserGraphMap emb₁ k).map_rel_iff'.mpr
            ((completeJoin_adj_inl _ _ s₁ s₂).mp hadj)
        · exact (kneserGraph_adj_iff_disjoint hk _ _).mpr (hdisj_emb s₁ t₂)
        · exact (kneserGraph_adj_iff_disjoint hk _ _).mpr (hdisj_emb s₂ t₁).symm
        · exact (kneserGraphMap emb₂ k).map_rel_iff'.mpr
            ((completeJoin_adj_inr _ _ t₁ t₂).mp hadj) }
  rw [← multiChromaticNumber_completeJoin]
  exact multiChromaticNumber_mono_of_hom hom k'

/-- Finite ground-set partition superadditivity: if `1 ≤ k` and `∑ i : Fin t, m i = n`, then
the sum of `(kneserGraph (Fin (m i)) k).multiChromaticNumber k'` over `i : Fin t` is at most
`(kneserGraph (Fin n) k).multiChromaticNumber k'`. -/
theorem sum_multiChromaticNumber_kneserGraph_le {t n k k' : ℕ} (hk : 1 ≤ k) {m : Fin t → ℕ}
    (hsum : ∑ i, m i = n) :
    ∑ i, (kneserGraph (Fin (m i)) k).multiChromaticNumber k' ≤
      (kneserGraph (Fin n) k).multiChromaticNumber k' := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    have hlast_le : m (Fin.last t) ≤ n := by omega
    have hinit_sum : ∑ i : Fin t, m (Fin.castSucc i) = n - m (Fin.last t) := by omega
    have h1 := ih hinit_sum
    have h2 := multiChromaticNumber_kneserGraph_split_add_le (k' := k') hk hlast_le
    omega

private def partScore (k q r x : ℕ) : ℤ :=
  if x < k then 0
  else if x < 2 * k then ((q * k - r : ℕ) : ℤ)
  else (q * x : ℤ) - ⌊((x * r : ℚ) / k)⌋

private lemma sum_partScore_eq {t k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (m : Fin t → ℕ) :
    ∑ i : Fin t, partScore k q r (m i) =
      ((Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k)).card * (q * k - r) : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 * k ≤ m i),
          ((q * m i : ℤ) - ⌊((m i * r : ℚ) / k)⌋) := by
  have hpart1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin t))
    (fun i : Fin t ↦ m i < k) (fun i ↦ partScore k q r (m i))).symm
  rw [hpart1]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ m i < k), partScore k q r (m i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt := (Finset.mem_filter.mp hi).2
    simp [partScore, hlt]
  rw [h1, zero_add]
  have hpart2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin t ↦ ¬ m i < k))
    (fun i : Fin t ↦ m i < 2 * k) (fun i ↦ partScore k q r (m i))).symm
  rw [hpart2]
  congr 1
  · have hfilter_eq : (Finset.univ.filter (fun i : Fin t ↦ ¬ m i < k)).filter
        (fun i : Fin t ↦ m i < 2 * k) =
        Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilter_eq]
    have hqk : r ≤ q * k := by
      have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
      omega
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k), partScore k q r (m i)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k),
            ((q * k - r : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hge, hlt2⟩ := (Finset.mem_filter.mp hi).2
          have hnlt : ¬ m i < k := by omega
          simp [partScore, hnlt, hlt2]
      _ = ((Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k)).card *
            (q * k - r) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hqk]
          push_cast
          rfl
  · have hfilter_eq : (Finset.univ.filter (fun i : Fin t ↦ ¬ m i < k)).filter
        (fun i : Fin t ↦ ¬ m i < 2 * k) =
        Finset.univ.filter (fun i : Fin t ↦ 2 * k ≤ m i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilter_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge2 : 2 * k ≤ m i := (Finset.mem_filter.mp hi).2
    have hnlt1 : ¬ m i < k := by omega
    have hnlt2 : ¬ m i < 2 * k := by omega
    simp [partScore, hnlt1, hnlt2]

private lemma partScore_le_multiChromaticNumber {k q r x : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) :
    partScore k q r x ≤ ((kneserGraph (Fin x) k).multiChromaticNumber (q * k - r) : ℤ) := by
  dsimp only [partScore]
  split_ifs with h1 h2
  · exact Nat.cast_nonneg _
  · have hk_le : k ≤ x := by omega
    have hbot : kneserGraph (Fin x) k = ⊥ := by
      apply kneserGraph_eq_bot_of_card_lt_two_mul
      simpa using h2
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin x))) (by simpa using hk_le)
    have hne : Nonempty {s : Finset (Fin x) // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
    rw [hbot, multiChromaticNumber_bot_of_nonempty]
  · have hx2 : 2 * k ≤ x := by omega
    obtain ⟨hceil, h1', _⟩ := ceil_div_le_multiChromaticNumber_kneserGraph_int hk hx2 hq hr
    rw [mul_comm (x : ℚ) (r : ℚ)]
    linarith

/-- **Three-regime index splitting lower bound for Kneser multi-coloring**: for `1 ≤ k`, `1 ≤ q`,
`r ≤ k - 1`, and any tuple `m : Fin t → ℕ` with `∑ i, m i = n`, separating indices into
`I₂ = {i | k ≤ m i < 2 * k}` and `I₃ = {i | 2 * k ≤ m i}` bounds
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)` below by
`(|I₂| * (q * k - r) : ℤ) + ∑ i ∈ I₃, ((q * m i : ℤ) - ⌊(m i * r : ℚ) / k⌋)`. -/
theorem split_index_lower_bound_kneserGraph {t n k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) {m : Fin t → ℕ} (hsum : ∑ i, m i = n) :
    ((Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k)).card * (q * k - r) : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 * k ≤ m i),
          ((q * m i : ℤ) - ⌊((m i * r : ℚ) / k)⌋) ≤
      ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) := by
  rw [← sum_partScore_eq hk hq hr]
  calc
    ∑ i : Fin t, partScore k q r (m i)
      ≤ ∑ i : Fin t, ((kneserGraph (Fin (m i)) k).multiChromaticNumber (q * k - r) : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ partScore_le_multiChromaticNumber hk hq hr
    _ = ((∑ i : Fin t, (kneserGraph (Fin (m i)) k).multiChromaticNumber (q * k - r) : ℕ) : ℤ) := by
        push_cast; rfl
    _ ≤ ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) := by
        exact_mod_cast sum_multiChromaticNumber_kneserGraph_le hk hsum

/-- **Ground-set splitting lower bound for Kneser multi-coloring**: for `1 ≤ k`, `1 ≤ q`,
`r ≤ k - 1`, and `m : Fin t → ℕ` satisfying `∑ i, m i = n` and `∀ i, 2 * k ≤ m i ∧ m i < 4 * k`,
`(q * n : ℤ) - ∑ i : Fin t, ⌊((m i * r : ℚ) / k)⌋` is at most
`((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ)`. -/
theorem split_lower_bound_kneserGraph {t n k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    {m : Fin t → ℕ} (hsum : ∑ i, m i = n) (hm : ∀ i, 2 * k ≤ m i ∧ m i < 4 * k) :
    (q * n : ℤ) - ∑ i : Fin t, ⌊((m i * r : ℚ) / k)⌋ ≤
      ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) := by
  have hlem := split_index_lower_bound_kneserGraph hk hq hr hsum
  have hI2 : Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun i _ h ↦ ?_
    have := (hm i).1; omega
  have hI3 : Finset.univ.filter (fun i : Fin t ↦ 2 * k ≤ m i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ (hm i).1
  rw [hI2, hI3, Finset.card_empty] at hlem
  simp only [Nat.cast_zero, zero_mul, zero_add] at hlem
  have hsum_q : ∑ i : Fin t, ((q * m i : ℤ) - ⌊((m i * r : ℚ) / k)⌋) =
      (q * n : ℤ) - ∑ i : Fin t, ⌊((m i * r : ℚ) / k)⌋ := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← hsum]
    push_cast
    rw [Finset.mul_sum]
  linarith

private lemma floor_nat_div_eq (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ⌊((a : ℚ) / k)⌋ = ((a / k : ℕ) : ℤ) := by
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
  rw [Int.floor_eq_iff, le_div_iff₀ hk_pos, div_lt_iff₀ hk_pos]
  have hdiv : (a / k) * k + a % k = a := by
    linarith [Nat.div_add_mod a k, Nat.mul_comm k (a / k)]
  have hmod : a % k < k := Nat.mod_lt a hk
  have h1 : (a / k) * k ≤ a := by omega
  have h2 : a < (a / k + 1) * k := by
    calc a = (a / k) * k + a % k := hdiv.symm
      _ < (a / k) * k + k := by omega
      _ = (a / k + 1) * k := by ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Natural-number formulation of the ground-set splitting lower bound: for `1 ≤ k`, `1 ≤ q`,
`r ≤ k - 1`, and `m : Fin t → ℕ` with `∑ i, m i = n` and `∀ i, 2 * k ≤ m i ∧ m i < 4 * k`,
`q * n - ∑ i : Fin t, m i * r / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)`. -/
theorem split_lower_bound_kneserGraph_nat {t n k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) {m : Fin t → ℕ} (hsum : ∑ i, m i = n)
    (hm : ∀ i, 2 * k ≤ m i ∧ m i < 4 * k) :
    q * n - ∑ i : Fin t, m i * r / k ≤
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) := by
  have hint := split_lower_bound_kneserGraph hk hq hr hsum hm
  have hfl_sum : ∑ i : Fin t, ⌊((m i * r : ℚ) / k)⌋ =
      ((∑ i : Fin t, m i * r / k : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [Nat.cast_mul] using floor_nat_div_eq (m i * r) hk
  rw [hfl_sum] at hint
  omega

private lemma partScore_two_mul {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    partScore k q r (2 * k) = 2 * ((q * k - r : ℕ) : ℤ) := by
  have hnlt1 : ¬ 2 * k < k := by omega
  have hnlt2 : ¬ 2 * k < 2 * k := by omega
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hqk : r ≤ q * k := by
    have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
    omega
  simp only [partScore, hnlt1, hnlt2, ↓reduceIte]
  have hfl : ⌊((2 * k * r : ℕ) : ℚ) / k⌋ = (2 * (r : ℤ)) := by
    have hq_eq : (((2 * k * r : ℕ) : ℚ) / k) = ((2 * (r : ℤ) : ℤ) : ℚ) := by push_cast; field_simp
    rw [hq_eq, Int.floor_intCast]
  push_cast at hfl ⊢
  rw [hfl, Nat.cast_sub hqk]; push_cast; ring

private lemma partScore_ge_two_mul_mono {k q r x y : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) (hx : 2 * k ≤ x) (hxy : x ≤ y) :
    partScore k q r x ≤ partScore k q r y := by
  have hy : 2 * k ≤ y := le_trans hx hxy
  have hx1 : ¬ x < k := by omega
  have hx2 : ¬ x < 2 * k := by omega
  have hy1 : ¬ y < k := by omega
  have hy2 : ¬ y < 2 * k := by omega
  simp only [partScore, hx1, hx2, hy1, hy2, ↓reduceIte]
  set d := y - x
  have hy_eq : y = x + d := (Nat.add_sub_cancel' hxy).symm
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
  have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hdr_le : ((d * r : ℚ) / k) ≤ (q : ℚ) * d := by
    rw [div_le_iff₀ hk_pos]
    have hqd : d ≤ q * d := by simpa using Nat.mul_le_mul_right d hq
    exact_mod_cast le_trans (Nat.mul_le_mul_left d (by omega : r ≤ k))
      (Nat.mul_le_mul_right k hqd)
  have hxr_lt : ((x * r : ℚ) / k) < (⌊((x * r : ℚ) / k)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hyr_lt : ⌊((y * r : ℚ) / k)⌋ < ⌊((x * r : ℚ) / k)⌋ + (q * d : ℤ) + 1 := by
    rw [Int.floor_lt]
    have hsplit : ((y * r : ℚ) / k) = ((x * r : ℚ) / k) + ((d * r : ℚ) / k) := by
      rw [hy_eq]; push_cast; field_simp
    rw [hsplit]; push_cast; linarith
  have hy_cast : (q * y : ℤ) = (q * x : ℤ) + (q * d : ℤ) := by rw [hy_eq]; push_cast; ring
  omega

private lemma partScore_mono {k q r x y : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (hxy : x ≤ y) :
    partScore k q r x ≤ partScore k q r y := by
  by_cases hx2 : 2 * k ≤ x
  · exact partScore_ge_two_mul_mono hk hq hr hx2 hxy
  · by_cases hy2 : 2 * k ≤ y
    · have h2k := partScore_ge_two_mul_mono hk hq hr le_rfl hy2
      rw [partScore_two_mul hk hq hr] at h2k
      have hx_lt2 : x < 2 * k := by omega
      refine le_trans (by simp only [partScore, hx_lt2, ↓reduceIte]; split_ifs <;> omega) h2k
    · have hx_lt2 : x < 2 * k := by omega
      have hy_lt2 : y < 2 * k := by omega
      simp only [partScore, hx_lt2, hy_lt2, ↓reduceIte]
      split_ifs with hx1 hy1
      · rfl
      · exact Nat.cast_nonneg _
      · omega
      · rfl

private lemma partScore_merge_mid {k q r a b : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (ha1 : k ≤ a) (ha2 : a < 2 * k) (hb1 : k ≤ b) :
    partScore k q r a + partScore k q r b ≤ partScore k q r (a + b) := by
  have ha_score : partScore k q r a = ((q * k - r : ℕ) : ℤ) := by
    simp [partScore, show ¬ a < k by omega, ha2]
  by_cases hb2 : b < 2 * k
  · have hb_score : partScore k q r b = ((q * k - r : ℕ) : ℤ) := by
      simp [partScore, show ¬ b < k by omega, hb2]
    rw [ha_score, hb_score, show ((q * k - r : ℕ) : ℤ) + ((q * k - r : ℕ) : ℤ) =
      2 * ((q * k - r : ℕ) : ℤ) by ring, ← partScore_two_mul hk hq hr]
    exact partScore_mono hk hq hr (by omega)
  · have hkb_score : partScore k q r (k + b) = ((q * k - r : ℕ) : ℤ) + partScore k q r b := by
      simp only [partScore, show ¬ k + b < k by omega, show ¬ k + b < 2 * k by omega,
        show ¬ b < k by omega, hb2, ↓reduceIte]
      have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hqk : r ≤ q * k := by
        have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
        omega
      have hfl : ⌊(((k + b : ℕ) * r : ℚ) / k)⌋ = (r : ℤ) + ⌊((b * r : ℚ) / k)⌋ := by
        have hsplit : (((k + b : ℕ) * r : ℚ) / k) = ((r : ℤ) : ℚ) + ((b * r : ℚ) / k) := by
          push_cast; field_simp
        rw [hsplit, Int.floor_intCast_add]
      push_cast at hfl ⊢
      rw [hfl, Nat.cast_sub hqk]; push_cast; ring
    rw [ha_score, ← hkb_score]
    exact partScore_mono hk hq hr (by omega)

private lemma partScore_split_four_mul {k q r c : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (hc : 4 * k ≤ c) :
    partScore k q r c = partScore k q r (2 * k) + partScore k q r (c - 2 * k) := by
  set d := c - 2 * k
  have hd_eq : d + 2 * k = c := Nat.sub_add_cancel (by omega)
  rw [partScore_two_mul hk hq hr]
  simp only [partScore, show ¬ c < k by omega, show ¬ c < 2 * k by omega,
    show ¬ d < k by omega, show ¬ d < 2 * k by omega, ↓reduceIte]
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hqk : r ≤ q * k := by
    have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
    omega
  have hfl : ⌊((c * r : ℚ) / k)⌋ = 2 * (r : ℤ) + ⌊((d * r : ℚ) / k)⌋ := by
    have hc_q : (c : ℚ) = (d : ℚ) + 2 * k := by exact_mod_cast hd_eq.symm
    have hsplit : ((c * r : ℚ) / k) = ((2 * (r : ℤ) : ℤ) : ℚ) + ((d * r : ℚ) / k) := by
      rw [hc_q]; push_cast; field_simp; ring
    rw [hsplit, Int.floor_intCast_add]
  have hqc : (q * c : ℤ) = (q * d : ℤ) + 2 * ((q : ℤ) * k) := by
    have hc_z : (c : ℤ) = (d : ℤ) + 2 * k := by exact_mod_cast hd_eq.symm
    linarith [show (q : ℤ) * ((d : ℤ) + 2 * k) = (q : ℤ) * d + 2 * ((q : ℤ) * k) by ring,
      congrArg ((q : ℤ) * ·) hc_z]
  rw [hfl, Nat.cast_sub hqk]; push_cast at hqc ⊢; linarith

private lemma list_extract_and_merge {k q r a : ℕ} {l : List ℕ} (ha_mem : a ∈ l)
    (ha_lt : a < l.sum) :
    ∃ (b : ℕ) (rest : List ℕ),
      b ∈ l ∧
        (∀ x ∈ rest, x ∈ l) ∧
        ((a + b) :: rest).length + 1 = l.length ∧
        ((a + b) :: rest).sum = l.sum ∧
        (l.map (partScore k q r)).sum - (partScore k q r a + partScore k q r b) =
          (rest.map (partScore k q r)).sum := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp ha_mem
  rcases hrest : l₁ ++ l₂ with _ | ⟨b, rest⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hrest
    simp only [List.nil_append, List.sum_cons, List.sum_nil, add_zero] at ha_lt
    omega
  · have hmem_sub : ∀ x ∈ l₁ ++ l₂, x ∈ l₁ ++ a :: l₂ := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem a h2)
    have hlen_app := congrArg List.length hrest
    have hsum_app := congrArg List.sum hrest
    have hmap_app := congrArg (fun xs ↦ (xs.map (partScore k q r)).sum) hrest
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons,
      List.map_append, List.map_cons] at hlen_app hsum_app hmap_app ⊢
    exact ⟨b, rest, hmem_sub b (by rw [hrest]; simp),
      fun x hx ↦ hmem_sub x (by rw [hrest]; exact List.mem_cons_of_mem b hx),
      by omega, by omega, by linarith⟩

private lemma list_elim_lt_k {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    ∀ (sz : ℕ) (l : List ℕ), l.length ≤ sz → 2 * k ≤ l.sum →
      ∃ l' : List ℕ, l'.sum = l.sum ∧ (∀ x ∈ l', k ≤ x) ∧
        (l.map (partScore k q r)).sum ≤ (l'.map (partScore k q r)).sum
  | 0, l, hlen, hsum => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst hl; simp at hsum; omega
  | sz + 1, l, hlen, hsum => by
    by_cases hall : ∀ x ∈ l, k ≤ x
    · exact ⟨l, rfl, hall, le_rfl⟩
    · push Not at hall
      obtain ⟨a, ha_mem, ha_lt⟩ := hall
      obtain ⟨b, rest, -, -, hlen_eq, hsum_eq, hsc_diff⟩ :=
        list_extract_and_merge (k := k) (q := q) (r := r) ha_mem (by omega)
      have ha0 : partScore k q r a = 0 := by simp [partScore, ha_lt]
      have hmono := partScore_mono (k := k) (q := q) (r := r) hk hq hr (Nat.le_add_left b a)
      obtain ⟨l', hl'_sum, hl'_all, hl'_score⟩ :=
        list_elim_lt_k hk hq hr sz ((a + b) :: rest) (by omega) (by omega)
      refine ⟨l', hl'_sum.trans hsum_eq, hl'_all, ?_⟩
      simp only [List.map_cons, List.sum_cons] at hl'_score; linarith

private lemma list_elim_lt_two_mul_k {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    ∀ (sz : ℕ) (l : List ℕ), l.length ≤ sz → 2 * k ≤ l.sum → (∀ x ∈ l, k ≤ x) →
      ∃ l' : List ℕ, l'.sum = l.sum ∧ (∀ x ∈ l', 2 * k ≤ x) ∧
        (l.map (partScore k q r)).sum ≤ (l'.map (partScore k q r)).sum
  | 0, l, hlen, hsum, _ => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst hl; simp at hsum; omega
  | sz + 1, l, hlen, hsum, hall_k => by
    by_cases hall2 : ∀ x ∈ l, 2 * k ≤ x
    · exact ⟨l, rfl, hall2, le_rfl⟩
    · push Not at hall2
      obtain ⟨a, ha_mem, ha_lt⟩ := hall2
      obtain ⟨b, rest, hb_in, hrest_in, hlen_eq, hsum_eq, hsc_diff⟩ :=
        list_extract_and_merge (k := k) (q := q) (r := r) ha_mem (by omega)
      have hmerge := partScore_merge_mid (k := k) (q := q) (r := r) hk hq hr
        (hall_k a ha_mem) ha_lt (hall_k b hb_in)
      have hall_next : ∀ x ∈ (a + b) :: rest, k ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx_r
        · have := hall_k a ha_mem; omega
        · exact hall_k x (hrest_in x hx_r)
      obtain ⟨l', hl'_sum, hl'_all, hl'_score⟩ :=
        list_elim_lt_two_mul_k hk hq hr sz ((a + b) :: rest) (by omega) (by omega) hall_next
      refine ⟨l', hl'_sum.trans hsum_eq, hl'_all, ?_⟩
      simp only [List.map_cons, List.sum_cons] at hl'_score
      linarith

private lemma split_single_ge_two_mul {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    ∀ (fuel x : ℕ), x ≤ fuel → 2 * k ≤ x →
      ∃ s : List ℕ, s.sum = x ∧ (∀ y ∈ s, 2 * k ≤ y ∧ y < 4 * k) ∧
        (s.map (partScore k q r)).sum = partScore k q r x
  | 0, x, hfuel, hx => by omega
  | fuel + 1, x, hfuel, hx => by
    by_cases hx4 : x < 4 * k
    · exact ⟨[x], by simp,
        fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact ⟨hx, hx4⟩, by simp⟩
    · have hc : 4 * k ≤ x := by omega
      obtain ⟨s, hs_sum, hs_bounds, hs_score⟩ :=
        split_single_ge_two_mul hk hq hr fuel (x - 2 * k) (by omega) (by omega)
      refine ⟨(2 * k) :: s, by simp [hs_sum]; omega, fun y hy ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨le_rfl, by omega⟩
        · exact hs_bounds y hy'
      · simp only [List.map_cons, List.sum_cons, hs_score]
        exact (partScore_split_four_mul hk hq hr hc).symm

private lemma list_split_ge_two_mul {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    ∀ (l : List ℕ), (∀ x ∈ l, 2 * k ≤ x) →
      ∃ l' : List ℕ, l'.sum = l.sum ∧ (∀ y ∈ l', 2 * k ≤ y ∧ y < 4 * k) ∧
        (l'.map (partScore k q r)).sum = (l.map (partScore k q r)).sum
  | [], _ => ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | x :: xs, hall => by
    obtain ⟨s, hs_sum, hs_b, hs_sc⟩ :=
      split_single_ge_two_mul hk hq hr x x le_rfl (hall x List.mem_cons_self)
    obtain ⟨t, ht_sum, ht_b, ht_sc⟩ :=
      list_split_ge_two_mul hk hq hr xs (fun z hz ↦ hall z (List.mem_cons_of_mem x hz))
    refine ⟨s ++ t, by simp [hs_sum, ht_sum], fun y hy ↦ ?_, by simp [hs_sc, ht_sc]⟩
    rcases List.mem_append.mp hy with hys | hyt
    · exact hs_b y hys
    · exact ht_b y hyt

/-- **Optimality of restricting ground-set splits to `[2 * k, 4 * k)`**: for `1 ≤ k`,
`2 * k ≤ n`, `1 ≤ q`, `r ≤ k - 1`, and any partition `m : Fin t → ℕ` summing to `n`, there exist
`t' : ℕ` and `m' : Fin t' → ℕ` with `∑ j, m' j = n` and `∀ j, 2 * k ≤ m' j ∧ m' j < 4 * k` whose
splitting lower bound `(q * n : ℤ) - ∑ j, ⌊(m' j * r : ℚ) / k⌋` is at least the three-regime
partition bound of `m`. -/
theorem exists_optimal_split_in_two_mul_four_mul {t n k q r : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q) (hr : r ≤ k - 1) {m : Fin t → ℕ} (hsum : ∑ i, m i = n) :
    ∃ (t' : ℕ) (m' : Fin t' → ℕ),
      (∑ j, m' j = n) ∧
        (∀ j, 2 * k ≤ m' j ∧ m' j < 4 * k) ∧
        ((Finset.univ.filter (fun i : Fin t ↦ k ≤ m i ∧ m i < 2 * k)).card * (q * k - r) : ℤ) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 * k ≤ m i),
              ((q * m i : ℤ) - ⌊((m i * r : ℚ) / k)⌋) ≤
          (q * n : ℤ) - ∑ j : Fin t', ⌊((m' j * r : ℚ) / k)⌋ := by
  let l₀ : List ℕ := List.ofFn m
  have hl₀_sum : l₀.sum = n := by rw [List.sum_ofFn]; exact hsum
  obtain ⟨l₁, hl₁_sum, hl₁_k, hl₁_sc⟩ :=
    list_elim_lt_k hk hq hr l₀.length l₀ le_rfl (by omega)
  obtain ⟨l₂, hl₂_sum, hl₂_2k, hl₂_sc⟩ :=
    list_elim_lt_two_mul_k hk hq hr l₁.length l₁ le_rfl (by omega) hl₁_k
  obtain ⟨l₃, hl₃_sum, hl₃_b, hl₃_sc⟩ := list_split_ge_two_mul hk hq hr l₂ hl₂_2k
  let m' : Fin l₃.length → ℕ := l₃.get
  have hm'_ofFn : List.ofFn m' = l₃ := List.ofFn_get l₃
  have hm'_sum : ∑ j : Fin l₃.length, m' j = n := by
    rw [← List.sum_ofFn, hm'_ofFn, hl₃_sum, hl₂_sum, hl₁_sum, hl₀_sum]
  have hm'_bounds : ∀ j : Fin l₃.length, 2 * k ≤ m' j ∧ m' j < 4 * k := fun j ↦
    hl₃_b (l₃.get j) (List.get_mem l₃ j)
  refine ⟨l₃.length, m', hm'_sum, hm'_bounds, ?_⟩
  rw [← sum_partScore_eq hk hq hr]
  have hsc_m : ∑ i : Fin t, partScore k q r (m i) = (l₀.map (partScore k q r)).sum := by
    change ∑ i : Fin t, ((partScore k q r ∘ m) i) = _; rw [← List.sum_ofFn, ← List.map_ofFn]
  have hsc_m' : (l₃.map (partScore k q r)).sum =
      (q * n : ℤ) - ∑ j : Fin l₃.length, ⌊((m' j * r : ℚ) / k)⌋ := by
    calc (l₃.map (partScore k q r)).sum = ∑ j : Fin l₃.length, partScore k q r (m' j) := by
          change (l₃.map (partScore k q r)).sum = ∑ j : Fin l₃.length, ((partScore k q r ∘ m') j)
          rw [← List.sum_ofFn, ← List.map_ofFn, hm'_ofFn]
      _ = ∑ j : Fin l₃.length, ((q * m' j : ℤ) - ⌊((m' j * r : ℚ) / k)⌋) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj2 := (hm'_bounds j).1
          simp [partScore, show ¬ m' j < k by omega, show ¬ m' j < 2 * k by omega]
      _ = (q * n : ℤ) - ∑ j : Fin l₃.length, ⌊((m' j * r : ℚ) / k)⌋ := by
          rw [Finset.sum_sub_distrib]; congr 1; rw [← hm'_sum]; push_cast; rw [Finset.mul_sum]
  linarith

/-- Splitting `n = t * (2 * k + 1)` into `t` equal parts of size `2 * k + 1` gives the lower bound
`q * (t * (2 * k + 1)) - 2 * r * t` on
`(kneserGraph (Fin (t * (2 * k + 1))) k).multiChromaticNumber (q * k - r)`. -/
theorem split_example_mul_two_mul_add_one {t k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) :
    q * (t * (2 * k + 1)) - 2 * r * t ≤
      (kneserGraph (Fin (t * (2 * k + 1))) k).multiChromaticNumber (q * k - r) := by
  let m : Fin t → ℕ := fun _ ↦ 2 * k + 1
  have hbound := split_lower_bound_kneserGraph_nat (n := t * (2 * k + 1)) hk hq hr (m := m)
    (by simp [m]) (fun _ ↦ by dsimp only [m]; exact ⟨by omega, by omega⟩)
  have hdiv : (2 * k + 1) * r / k = 2 * r := by
    rw [show (2 * k + 1) * r = r + 2 * r * k by ring, Nat.add_mul_div_right _ _ hk,
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
  have hsum_div : ∑ i : Fin t, m i * r / k = 2 * r * t :=
    (Finset.sum_congr rfl fun _ _ ↦ hdiv).trans (by simp [Nat.mul_comm])
  rwa [hsum_div] at hbound

/-- At `(n, k, r) = (76, 7, 4)`, splitting `76` as `![19, 19, 19, 19]` gives the lower bound
`(76 * q : ℤ) - 40 ≤ χ_{q * 7 - 4}(K(76, 7))`, strictly improving on the `5`-part split
`![15, 15, 15, 15, 16]` which gives `(76 * q : ℤ) - 41`. -/
theorem split_example_76_7_4 {q : ℕ} (hq : 1 ≤ q) :
    (∑ i : Fin 5, ![15, 15, 15, 15, 16] i = 76) ∧
      (∀ i : Fin 5, 2 * 7 ≤ ![15, 15, 15, 15, 16] i ∧ ![15, 15, 15, 15, 16] i < 4 * 7) ∧
      (q * 76 : ℤ) - ∑ i : Fin 5, ⌊(((![15, 15, 15, 15, 16] : Fin 5 → ℕ) i * 4 : ℚ) / 7)⌋ =
        (76 * (q : ℤ)) - 41 ∧
      (∑ i : Fin 4, ![19, 19, 19, 19] i = 76) ∧
      (∀ i : Fin 4, 2 * 7 ≤ ![19, 19, 19, 19] i ∧ ![19, 19, 19, 19] i < 4 * 7) ∧
      (q * 76 : ℤ) - ∑ i : Fin 4, ⌊(((![19, 19, 19, 19] : Fin 4 → ℕ) i * 4 : ℚ) / 7)⌋ =
        (76 * (q : ℤ)) - 40 ∧
      (76 * (q : ℤ)) - 41 < (76 * (q : ℤ)) - 40 ∧
      (76 * (q : ℤ)) - 40 ≤
        ((kneserGraph (Fin 76) 7).multiChromaticNumber (q * 7 - 4) : ℤ) := by
  let m5 : Fin 5 → ℕ := ![15, 15, 15, 15, 16]
  let m4 : Fin 4 → ℕ := ![19, 19, 19, 19]
  have hsum5 : ∑ i : Fin 5, m5 i = 76 := by decide
  have hb5 : ∀ i : Fin 5, 2 * 7 ≤ m5 i ∧ m5 i < 4 * 7 := by decide
  have hfl5 : ∑ i : Fin 5, ⌊((m5 i * 4 : ℚ) / 7)⌋ = 41 := by
    rw [Fin.sum_univ_five]; dsimp only [m5]; norm_num
  have hsum4 : ∑ i : Fin 4, m4 i = 76 := by decide
  have hb4 : ∀ i : Fin 4, 2 * 7 ≤ m4 i ∧ m4 i < 4 * 7 := by decide
  have hfl4 : ∑ i : Fin 4, ⌊((m4 i * 4 : ℚ) / 7)⌋ = 40 := by
    rw [Fin.sum_univ_four]; dsimp only [m4]; norm_num
  have hchi := split_lower_bound_kneserGraph (k := 7) (q := q) (r := 4)
    (by omega) hq (by omega) hsum4 hb4
  refine ⟨hsum5, hb5,
    by change (q * 76 : ℤ) - ∑ i : Fin 5, ⌊((m5 i * 4 : ℚ) / 7)⌋ = _; rw [hfl5]; ring,
    hsum4, hb4,
    by change (q * 76 : ℤ) - ∑ i : Fin 4, ⌊((m4 i * 4 : ℚ) / 7)⌋ = _; rw [hfl4]; ring,
    by omega, by simp only [Nat.cast_ofNat] at hchi; rw [hfl4] at hchi; linarith⟩

/-- At `(n, k, r) = (79, 10, 6)`, both uneven splits `![23, 28, 28]` and `![23, 23, 33]` achieve
the bound `(79 * q : ℤ) - 45 ≤ χ_{q * 10 - 6}(K(79, 10))`, strictly improving on the balanced
split `![26, 26, 27]` (`79 * q - 46`) and attaining the global maximum over all admissible
`[20, 40)` splits of `79`. -/
theorem split_example_79_10_6 {q : ℕ} (hq : 1 ≤ q) :
    (∑ i : Fin 3, ![23, 28, 28] i = 79) ∧
      (∀ i : Fin 3, 2 * 10 ≤ ![23, 28, 28] i ∧ ![23, 28, 28] i < 4 * 10) ∧
      (q * 79 : ℤ) - ∑ i : Fin 3, ⌊(((![23, 28, 28] : Fin 3 → ℕ) i * 6 : ℚ) / 10)⌋ =
        (79 * (q : ℤ)) - 45 ∧
      (∑ i : Fin 3, ![23, 23, 33] i = 79) ∧
      (∀ i : Fin 3, 2 * 10 ≤ ![23, 23, 33] i ∧ ![23, 23, 33] i < 4 * 10) ∧
      (q * 79 : ℤ) - ∑ i : Fin 3, ⌊(((![23, 23, 33] : Fin 3 → ℕ) i * 6 : ℚ) / 10)⌋ =
        (79 * (q : ℤ)) - 45 ∧
      (q * 79 : ℤ) - ∑ i : Fin 3, ⌊(((![26, 26, 27] : Fin 3 → ℕ) i * 6 : ℚ) / 10)⌋ =
        (79 * (q : ℤ)) - 46 ∧
      (79 * (q : ℤ)) - 45 ≤
        ((kneserGraph (Fin 79) 10).multiChromaticNumber (q * 10 - 6) : ℤ) ∧
      (∀ (t : ℕ) (m : Fin t → ℕ), ∑ i, m i = 79 → (∀ i, 2 * 10 ≤ m i ∧ m i < 4 * 10) →
        (q * 79 : ℤ) - ∑ i : Fin t, ⌊((m i * 6 : ℚ) / 10)⌋ ≤ (79 * (q : ℤ)) - 45) := by
  let mA : Fin 3 → ℕ := ![23, 28, 28]
  let mB : Fin 3 → ℕ := ![23, 23, 33]
  let mC : Fin 3 → ℕ := ![26, 26, 27]
  have hsumA : ∑ i : Fin 3, mA i = 79 := by decide
  have hbA : ∀ i : Fin 3, 2 * 10 ≤ mA i ∧ mA i < 4 * 10 := by decide
  have hflA : ∑ i : Fin 3, ⌊((mA i * 6 : ℚ) / 10)⌋ = 45 := by
    rw [Fin.sum_univ_three]; dsimp only [mA]; norm_num
  have hsumB : ∑ i : Fin 3, mB i = 79 := by decide
  have hbB : ∀ i : Fin 3, 2 * 10 ≤ mB i ∧ mB i < 4 * 10 := by decide
  have hflB : ∑ i : Fin 3, ⌊((mB i * 6 : ℚ) / 10)⌋ = 45 := by
    rw [Fin.sum_univ_three]; dsimp only [mB]; norm_num
  have hflC : ∑ i : Fin 3, ⌊((mC i * 6 : ℚ) / 10)⌋ = 46 := by
    rw [Fin.sum_univ_three]; dsimp only [mC]; norm_num
  have hchi := split_lower_bound_kneserGraph (k := 10) (q := q) (r := 6)
    (by omega) hq (by omega) hsumA hbA
  refine ⟨hsumA, hbA,
    by change (q * 79 : ℤ) - ∑ i : Fin 3, ⌊((mA i * 6 : ℚ) / 10)⌋ = _; rw [hflA]; ring,
    hsumB, hbB,
    by change (q * 79 : ℤ) - ∑ i : Fin 3, ⌊((mB i * 6 : ℚ) / 10)⌋ = _; rw [hflB]; ring,
    by change (q * 79 : ℤ) - ∑ i : Fin 3, ⌊((mC i * 6 : ℚ) / 10)⌋ = _; rw [hflC]; ring,
    by simp only [Nat.cast_ofNat] at hchi; rw [hflA] at hchi; linarith, ?_⟩
  intro t m hm_sum hm_b
  have ht_ge : 3 ≤ t := by
    by_contra! hlt
    have : ∑ i : Fin t, m i ≤ ∑ _i : Fin t, 39 :=
      Finset.sum_le_sum fun i _ ↦ by have := (hm_b i).2; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have ht_le : t ≤ 3 := by
    by_contra! hgt
    have : ∑ _i : Fin t, 20 ≤ ∑ i : Fin t, m i := Finset.sum_le_sum fun i _ ↦ (hm_b i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain rfl : t = 3 := by omega
  have hfl_nat : ∑ i : Fin 3, ⌊((m i * 6 : ℚ) / 10)⌋ =
      ((∑ i : Fin 3, m i * 6 / 10 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [Nat.cast_mul] using floor_nat_div_eq (m i * 6) (by decide : 1 ≤ 10)
  rw [hfl_nat]
  have hrem_le : ∀ i : Fin 3, (m i * 6) % 10 ≤ 8 := fun i ↦
    (by decide : ∀ x : ℕ, x < 40 → (x * 6) % 10 ≤ 8) (m i) (hm_b i).2
  have hdiv_sum : 45 ≤ ∑ i : Fin 3, m i * 6 / 10 := by
    have htot : ∑ i : Fin 3, m i * 6 = 474 := by rw [← Finset.sum_mul, hm_sum]; decide
    have hsplit : ∑ i : Fin 3, m i * 6 =
        10 * (∑ i : Fin 3, m i * 6 / 10) + ∑ i : Fin 3, (m i * 6) % 10 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Nat.div_add_mod (m i * 6) 10).symm
    have hmod_sum : ∑ i : Fin 3, (m i * 6) % 10 ≤ 24 :=
      (Finset.sum_le_sum fun i _ ↦ hrem_le i).trans_eq (by decide)
    omega
  have hdiv_z : (45 : ℤ) ≤ ((∑ i : Fin 3, m i * 6 / 10 : ℕ) : ℤ) := by exact_mod_cast hdiv_sum
  linarith [show (q * 79 : ℤ) = 79 * (q : ℤ) by ring]

end GroundSetSplitting

/-! ### 6. Symmetric Multi-Colorability Equivalence -/

section SymmetricEquivalence

private lemma kneserGraph_mutual_multiChromaticNumber_le_iff {n k n' k' : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) (hk' : 1 ≤ k') (hn' : 2 * k' ≤ n') :
    ((kneserGraph (Fin n) k).multiChromaticNumber k' ≤ n' ∧
        (kneserGraph (Fin n') k').multiChromaticNumber k ≤ n) ↔
      (n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k') := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hmul₁ := (mul_le_multiChromaticNumber_kneserGraph_mul hk hn k').trans
      (Nat.mul_le_mul_right k h₁)
    have hmul₂ := (mul_le_multiChromaticNumber_kneserGraph_mul hk' hn' k).trans
      (Nat.mul_le_mul_right k' h₂)
    have hprod_eq : k' * n = n' * k := le_antisymm hmul₁ (by linarith)
    by_cases hn_eq : n = 2 * k
    · right
      refine ⟨hn_eq, ?_⟩
      rw [hn_eq] at hprod_eq
      have h2 : (2 * k') * k = n' * k := by
        linarith [show k' * (2 * k) = (2 * k') * k by ring]
      exact (Nat.eq_of_mul_eq_mul_right hk h2).symm
    · left
      have hn_gt : 2 * k + 1 ≤ n := by omega
      have hn'_gt : 2 * k' + 1 ≤ n' := by
        have hlt : (2 * k') * k < n' * k := by
          calc (2 * k') * k = k' * (2 * k) := by ring
            _ < k' * n := Nat.mul_lt_mul_of_pos_left (by omega) hk'
            _ = n' * k := hprod_eq
        have : 2 * k' < n' := Nat.lt_of_mul_lt_mul_right hlt
        omega
      have heq₁ : (kneserGraph (Fin n) k).multiChromaticNumber k' * k = k' * n :=
        le_antisymm ((Nat.mul_le_mul_right k h₁).trans_eq hprod_eq.symm)
          (mul_le_multiChromaticNumber_kneserGraph_mul hk hn k')
      have heq₂ : (kneserGraph (Fin n') k').multiChromaticNumber k * k' = k * n' :=
        le_antisymm ((Nat.mul_le_mul_right k' h₂).trans_eq (by linarith))
          (mul_le_multiChromaticNumber_kneserGraph_mul hk' hn' k)
      have hdvd₁ : k ∣ k' :=
        (multiChromaticNumber_kneserGraph_mul_eq_iff_dvd hk hn_gt hk').mp heq₁
      have hdvd₂ : k' ∣ k :=
        (multiChromaticNumber_kneserGraph_mul_eq_iff_dvd hk' hn'_gt hk).mp heq₂
      have hk_eq : k = k' := Nat.dvd_antisymm hdvd₁ hdvd₂
      subst hk_eq
      rw [Nat.mul_comm n' k] at hprod_eq
      exact ⟨Nat.eq_of_mul_eq_mul_left hk hprod_eq, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨multiChromaticNumber_le (kneserGraph_multiColorable_self n k),
        multiChromaticNumber_le (kneserGraph_multiColorable_self n k)⟩
    · exact ⟨multiChromaticNumber_le
          (multiColorable_two_mul_of_colorable_two (colorable_two_kneserGraph_two_mul hk) k'),
        multiChromaticNumber_le
          (multiColorable_two_mul_of_colorable_two (colorable_two_kneserGraph_two_mul hk') k)⟩

/-- **Symmetric multi-colorability classification on finite graphs**: for `1 ≤ k`, `2 * k ≤ n`,
`1 ≤ k'`, and `2 * k' ≤ n'`, every finite simple graph is `(n, k)`-colorable iff
`(n', k')`-colorable precisely when `(n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k')`. -/
theorem forall_finite_multiColorable_iff_iff {n k n' k' : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hk' : 1 ≤ k') (hn' : 2 * k' ≤ n') :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.MultiColorable n k ↔ G.MultiColorable n' k') ↔
      (n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k') := by
  rw [← kneserGraph_mutual_multiChromaticNumber_le_iff hk hn hk' hn',
    ← forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le hk,
    ← forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le hk']
  exact ⟨fun h ↦ ⟨fun V _ G hc ↦ (h V G).mp hc, fun V _ G hc ↦ (h V G).mpr hc⟩,
    fun ⟨h₁, h₂⟩ V _ G ↦ ⟨h₁ V G, h₂ V G⟩⟩

universe u in
/-- **Universe-polymorphic symmetric multi-colorability classification**: for `1 ≤ k`,
`2 * k ≤ n`, `1 ≤ k'`, and `2 * k' ≤ n'`, every simple graph in `Type u` is `(n, k)`-colorable
iff `(n', k')`-colorable precisely when `(n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k')`. -/
theorem forall_multiColorable_iff_iff {n k n' k' : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hk' : 1 ≤ k') (hn' : 2 * k' ≤ n') :
    (∀ ⦃V : Type u⦄ (G : SimpleGraph V),
      G.MultiColorable n k ↔ G.MultiColorable n' k') ↔
      (n = n' ∧ k = k') ∨ (n = 2 * k ∧ n' = 2 * k') := by
  rw [← kneserGraph_mutual_multiChromaticNumber_le_iff hk hn hk' hn',
    ← forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le.{u} hk,
    ← forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le.{u} hk']
  exact ⟨fun h ↦ ⟨fun V G hc ↦ (h G).mp hc, fun V G hc ↦ (h G).mpr hc⟩,
    fun ⟨h₁, h₂⟩ V G ↦ ⟨@h₁ V G, @h₂ V G⟩⟩

end SymmetricEquivalence

end Papers.arxiv_2407_05730
