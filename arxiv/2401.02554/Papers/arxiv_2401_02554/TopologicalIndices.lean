module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"A note on the eigenvalues of zero divisor graphs associated with commutative rings",
arXiv:2401.02554 (v2), https://arxiv.org/abs/2401.02554.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.TopologicalIndex.Parametric
public import Papers.arxiv_2401_02554.RingStructure

/-!
# Topological Indices of the Zero-Divisor Graph of `(ℤ/pℤ)[X] / ⟨X⁴⟩`

This module formalizes under standard Lean axioms the vertex-degree-based (VDB) topological
indices and Zagreb ratio inequalities on the Anderson–Livingston zero-divisor graph
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)` of `ModXPowFour p := (ZMod p)[X] ⧸ Ideal.span {X⁴}`
for prime `p`, following Section 3 of Bilal Ahmad Rather, *"A note on the eigenvalues of zero
divisor graphs associated with commutative rings"*, arXiv:2401.02554v2:

1. **Master VDB and exponential degree-sum formulas**: exact four-block formulas for
   `SimpleGraph.edgeDegreeSum`, `SimpleGraph.degreeTopologicalIndex`, and Rada's exponential index
   `SimpleGraph.expDegreeSum` over the split vertex partition `(A, B, C)` with block degrees
   `(p ^ 3 - 2, p ^ 2 - 2, p - 1)`.
2. **First and second Zagreb indices and real edge count**: closed polynomial formulas for
   `firstZagrebIndex` ($M_1$) and `secondZagrebIndex` ($M_2$), the `(p - 1)`-factored form of
   $M_2$, and the real edge-count identity.
3. **Concrete `p = 3` evaluations and refutation of Johnson–Sankar's $M_2$ formula**: exact values
   $M_1 = 1616$ and $M_2 = 5260$ on `Γ((ℤ/3ℤ)[X]/⟨X⁴⟩)`, together with disproofs of both the `12`
   typesetting and the `1 / 2` form ($6008 \neq 5260$) of Johnson & Sankar's second Zagreb formula.
4. **Hansen–Vukičević Zagreb ratio inequality**: strict positivity ($\ge 14$) and strict
   monotonicity on $[2, \infty)$ of the degree-`7` comparison polynomial, the exact cross-multiplied
   difference identity, strict and non-strict Zagreb ratio inequalities
   $M_1(G) / |V(G)| < M_2(G) / |E(G)|$, and `SimpleGraph.IsHansenVukicevic`.
5. **Parametric and classical VDB specializations and fourth-summand errata disproofs**: repaired
   closed formulas for `generalRandicIndex` ($R_\alpha$), `generalSumConnectivityIndex`
   ($\chi_\alpha$), `generalInverseSumIndegIndex` ($S_\alpha$), `generalSomborIndex` ($SO_\alpha$),
   `randicIndex` ($R$), `agIndex` ($AG$), `isiIndex` ($ISI$), `somborIndex` ($SO$), and
   `forgottenIndex` ($F$), alongside compiling `p = 3, α = 1` counterexamples to the printed fourth
   summands in Corollary 3.6(i)–(iv).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2401_02554`:

* `edgeDegreeSum_zeroDivisorGraph_modXPowFour`,
  `degreeTopologicalIndex_zeroDivisorGraph_modXPowFour`,
  `expDegreeSum_zeroDivisorGraph_modXPowFour`.
* `firstZagrebIndex_zeroDivisorGraph_modXPowFour`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour_factored`,
  `card_edgeFinset_real_zeroDivisorGraph_modXPowFour`.
* `firstZagrebIndex_zeroDivisorGraph_modXPowFour_three`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour_three`,
  `secondZagrebIndex_modXPowFour_three_ne_johnson_printed`,
  `secondZagrebIndex_modXPowFour_three_ne_johnson_half`,
  `not_forall_prime_johnson_secondZagrebIndex`,
  `not_forall_prime_johnson_secondZagrebIndex_printed`.
* `fourteen_le_zagrebComparisonPoly_of_two_le`, `zagrebComparisonPoly_pos_of_two_le`,
  `zagrebComparisonPoly_strictMonoOn_Ici_two`,
  `secondZagreb_mul_card_sub_firstZagreb_mul_edges_modXPowFour`,
  `firstZagrebIndex_div_card_lt_secondZagrebIndex_div_card_edges_modXPowFour`,
  `firstZagrebIndex_div_card_le_secondZagrebIndex_div_card_edges_modXPowFour`,
  `isHansenVukicevic_zeroDivisorGraph_modXPowFour`.
* `generalRandicIndex_zeroDivisorGraph_modXPowFour`,
  `generalSumConnectivityIndex_zeroDivisorGraph_modXPowFour`,
  `generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour`,
  `generalSomborIndex_zeroDivisorGraph_modXPowFour`,
  `randicIndex_zeroDivisorGraph_modXPowFour`, `agIndex_zeroDivisorGraph_modXPowFour`,
  `isiIndex_zeroDivisorGraph_modXPowFour`, `somborIndex_zeroDivisorGraph_modXPowFour`,
  `forgottenIndex_zeroDivisorGraph_modXPowFour`,
  `counterexample_generalRandicIndex_printed_fourth_term`,
  `counterexample_generalSumConnectivityIndex_printed_fourth_term`,
  `counterexample_generalInverseSumIndegIndex_printed_fourth_term`,
  `counterexample_generalSomborIndex_printed_fourth_term`.

## Source correspondence

`Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`
(arXiv:2401.02554v2):
* `\label{section 3}` & `\label{vdb topological indices}` (lines 471–494):
  `edgeDegreeSum_zeroDivisorGraph_modXPowFour`,
  `degreeTopologicalIndex_zeroDivisorGraph_modXPowFour`,
  `expDegreeSum_zeroDivisorGraph_modXPowFour`,
  `randicIndex_zeroDivisorGraph_modXPowFour`, `agIndex_zeroDivisorGraph_modXPowFour`,
  `isiIndex_zeroDivisorGraph_modXPowFour`, `somborIndex_zeroDivisorGraph_modXPowFour`,
  `forgottenIndex_zeroDivisorGraph_modXPowFour`.
* `\label{vdb corollary}` (lines 496–503, 546–548):
  `firstZagrebIndex_zeroDivisorGraph_modXPowFour`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour_factored`,
  `card_edgeFinset_real_zeroDivisorGraph_modXPowFour`.
* `\label{johnsom theorem zagreb}` & Remark 3.4 (lines 505–519):
  `firstZagrebIndex_zeroDivisorGraph_modXPowFour_three`,
  `secondZagrebIndex_zeroDivisorGraph_modXPowFour_three`,
  `secondZagrebIndex_modXPowFour_three_ne_johnson_printed`,
  `secondZagrebIndex_modXPowFour_three_ne_johnson_half`,
  `not_forall_prime_johnson_secondZagrebIndex`,
  `not_forall_prime_johnson_secondZagrebIndex_printed`.
* `\label{conjecture}`, `\label{conj check 1}` & Proposition 3.5
  (lines 534–558): `fourteen_le_zagrebComparisonPoly_of_two_le`,
  `zagrebComparisonPoly_pos_of_two_le`, `zagrebComparisonPoly_strictMonoOn_Ici_two`,
  `secondZagreb_mul_card_sub_firstZagreb_mul_edges_modXPowFour`,
  `firstZagrebIndex_div_card_lt_secondZagrebIndex_div_card_edges_modXPowFour`,
  `firstZagrebIndex_div_card_le_secondZagrebIndex_div_card_edges_modXPowFour`,
  `isHansenVukicevic_zeroDivisorGraph_modXPowFour`.
* `\label{vdb corollary 2}` (lines 561–573):
  `generalRandicIndex_zeroDivisorGraph_modXPowFour`,
  `generalSumConnectivityIndex_zeroDivisorGraph_modXPowFour`,
  `generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour`,
  `generalSomborIndex_zeroDivisorGraph_modXPowFour`,
  `counterexample_generalRandicIndex_printed_fourth_term`,
  `counterexample_generalSumConnectivityIndex_printed_fourth_term`,
  `counterexample_generalInverseSumIndegIndex_printed_fourth_term`,
  `counterexample_generalSomborIndex_printed_fourth_term`.

## Formalization Notes

* Fourth summand in Corollary 3.6 (arXiv:2401.02554v2, lines 566–569):
  for the $p^2 (p - 1)^2 = (p^3 - p^2)(p - 1)$ edges between `A` (common degree $d_u = p^3 - 2$)
  and `C` (common degree $d_w = p - 1$), items (i)–(iv) print $d_v = p^2 - 2$ in place of
  $d_u = p^3 - 2$ (and $d_2$ in place of $d_w$ in the denominator of (iii)), and the accompanying
  inline displays on lines 476, 491, and 572 contain minor subscript typos $\phi_{d_u d_u}$ in
  place of $\phi_{d_u d_v}$ or $\phi_{d_v d_v}$. At $p = 3$ and $\alpha = 1$ ($d_u = 25$,
  $d_v = 7$, $d_w = 2$), the printed expressions evaluate to $3964$, $968$, $1493 / 8$, and
  $12716$, whereas the actual graph indices on `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` equal
  $5260$, $1616$, $4735 / 24$, and $33452$
  (`counterexample_generalRandicIndex_printed_fourth_term`,
  `counterexample_generalSumConnectivityIndex_printed_fourth_term`,
  `counterexample_generalInverseSumIndegIndex_printed_fourth_term`,
  `counterexample_generalSomborIndex_printed_fourth_term`). Replacing $d_v$ by $d_u = p^3 - 2$
  (and $d_2$ by $d_w = p - 1$) in the fourth summand yields the exact formulas proved in
  `generalRandicIndex_zeroDivisorGraph_modXPowFour`,
  `generalSumConnectivityIndex_zeroDivisorGraph_modXPowFour`,
  `generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour`, and
  `generalSomborIndex_zeroDivisorGraph_modXPowFour`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2401_02554

/-! ### Private Cast and Binomial Helpers for Prime Moduli -/

private lemma choose_two_cast_real {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  have h2r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub hn, Nat.cast_one] at h2r
  linarith

private lemma prime_real_casts (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 ∧
      ((p ^ 2 - 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 2 ∧
      ((p ^ 3 - 2 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 2 ∧
      ((p ^ 2 - p : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) ∧
      ((p ^ 3 - p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 3 - (p : ℝ) ^ 2 ∧
      ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 ∧
      ((p - 1).choose 2 : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) - 2) / 2 ∧
      ((p ^ 2 - p).choose 2 : ℝ) = ((p : ℝ) ^ 2 - (p : ℝ)) * ((p : ℝ) ^ 2 - (p : ℝ) - 1) / 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_sq : 4 ≤ p ^ 2 := by nlinarith
  have hp_cu : 8 ≤ p ^ 3 := by nlinarith
  have hp_add_le_sq : p + 1 ≤ p ^ 2 := by nlinarith
  have hsq_le_cu : p ^ 2 ≤ p ^ 3 := by nlinarith
  have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((p ^ 2 - p : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) := by
    rw [Nat.cast_sub (by omega : p ≤ p ^ 2), Nat.cast_pow]
  refine ⟨h1, ?_, ?_, h2, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega : 2 ≤ p ^ 2), Nat.cast_pow, Nat.cast_ofNat]
  · rw [Nat.cast_sub (by omega : 2 ≤ p ^ 3), Nat.cast_pow, Nat.cast_ofNat]
  · rw [Nat.cast_sub hsq_le_cu, Nat.cast_pow, Nat.cast_pow]
  · rw [Nat.cast_sub (by omega : 1 ≤ p ^ 3), Nat.cast_pow, Nat.cast_one]
  · rw [choose_two_cast_real (by omega : 1 ≤ p - 1), h1]; ring
  · rw [choose_two_cast_real (by omega : 1 ≤ p ^ 2 - p), h2]

private lemma prime_degree_pos (p : ℕ) [Fact p.Prime] :
    0 < (p : ℝ) ^ 3 - 2 ∧ 0 < (p : ℝ) ^ 2 - 2 ∧ 0 < (p : ℝ) - 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp 2
  have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hp 3
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 1. Master VDB and Exponential Topological Index Formulas -/

/-- Master four-block formula for any symmetric additive degree-based index
`SimpleGraph.edgeDegreeSum` on `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`,
expressed over the vertex partition `(A, B, C)` with common degrees `(p ^ 3 - 2, p ^ 2 - 2, p - 1)`.
-/
theorem edgeDegreeSum_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime]
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeDegreeSum w hw =
      ((p - 1).choose 2 : ℝ) * w (p ^ 3 - 2) (p ^ 3 - 2) +
        ((p - 1 : ℕ) : ℝ) * ((p ^ 2 - p : ℕ) : ℝ) * w (p ^ 3 - 2) (p ^ 2 - 2) +
        ((p ^ 2 - p).choose 2 : ℝ) * w (p ^ 2 - 2) (p ^ 2 - 2) +
        ((p ^ 3 - p ^ 2 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * w (p ^ 3 - 2) (p - 1) := by
  have hsplit := (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeDegreeSum_eq_of_splitThreePart
    w hw (disjoint_zeroDivisorPartA_partB p) (disjoint_zeroDivisorPartA_partC p)
    (disjoint_zeroDivisorPartB_partC p) (zeroDivisorPartA_union_partB_union_partC p)
    (isClique_zeroDivisorPartA p) (isClique_zeroDivisorPartB p) (isIndepSet_zeroDivisorPartC p)
    (fun _ hu _ hv ↦ adj_of_mem_zeroDivisorPartA_of_mem_partB hu hv)
    (fun _ hu _ hw' ↦ adj_of_mem_zeroDivisorPartA_of_mem_partC hu hw')
    (fun _ hv _ hw' ↦ not_adj_of_mem_zeroDivisorPartB_of_mem_partC hv hw')
    (fun _ hu ↦ degree_of_mem_zeroDivisorPartA hu)
    (fun _ hv ↦ degree_of_mem_zeroDivisorPartB hv)
    (fun _ hw' ↦ degree_of_mem_zeroDivisorPartC hw')
  simpa only [card_zeroDivisorPartA, card_zeroDivisorPartB, card_zeroDivisorPartC] using hsplit

/-- Master four-block formula for `SimpleGraph.degreeTopologicalIndex` on
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p` and symmetric weight
`φ : ℝ → ℝ → ℝ`. -/
theorem degreeTopologicalIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime]
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degreeTopologicalIndex φ =
      ((p - 1).choose 2 : ℝ) * φ ((p : ℝ) ^ 3 - 2) ((p : ℝ) ^ 3 - 2) +
        ((p : ℝ) - 1) * ((p : ℝ) ^ 2 - (p : ℝ)) * φ ((p : ℝ) ^ 3 - 2) ((p : ℝ) ^ 2 - 2) +
        ((p ^ 2 - p).choose 2 : ℝ) * φ ((p : ℝ) ^ 2 - 2) ((p : ℝ) ^ 2 - 2) +
        ((p : ℝ) ^ 3 - (p : ℝ) ^ 2) * ((p : ℝ) - 1) * φ ((p : ℝ) ^ 3 - 2) ((p : ℝ) - 1) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, -⟩ := prime_real_casts p
  rw [(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degreeTopologicalIndex_eq_edgeDegreeSum φ hφ,
    edgeDegreeSum_zeroDivisorGraph_modXPowFour, hc1, hc2, hc3, hc4, hc5]

/-- Four-block formula for Rada's exponential vertex-degree-based topological index
`SimpleGraph.expDegreeSum` on `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`. -/
theorem expDegreeSum_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime]
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).expDegreeSum w hw =
      ((p - 1).choose 2 : ℝ) * Real.exp (w (p ^ 3 - 2) (p ^ 3 - 2)) +
        ((p - 1 : ℕ) : ℝ) * ((p ^ 2 - p : ℕ) : ℝ) * Real.exp (w (p ^ 3 - 2) (p ^ 2 - 2)) +
        ((p ^ 2 - p).choose 2 : ℝ) * Real.exp (w (p ^ 2 - 2) (p ^ 2 - 2)) +
        ((p ^ 3 - p ^ 2 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * Real.exp (w (p ^ 3 - 2) (p - 1)) := by
  rw [SimpleGraph.expDegreeSum_def, edgeDegreeSum_zeroDivisorGraph_modXPowFour]

/-! ### 2. First and Second Zagreb Indices and Real Edge Cardinality -/

/-- Closed polynomial formula for the first Zagreb index $M_1(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$M_1(G) = p^7 - 11 p^4 + 11 p^3 + 3 p^2 - 4$. -/
theorem firstZagrebIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).firstZagrebIndex =
      (p : ℝ) ^ 7 - 11 * (p : ℝ) ^ 4 + 11 * (p : ℝ) ^ 3 + 3 * (p : ℝ) ^ 2 - 4 := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, -, hch1, hch2⟩ := prime_real_casts p
  rw [SimpleGraph.firstZagrebIndex_def, edgeDegreeSum_zeroDivisorGraph_modXPowFour,
    hc1, hc2, hc3, hc4, hc5, hch1, hch2]
  ring

/-- Closed polynomial formula for the second Zagreb index $M_2(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$M_2(G) = \frac{1}{2}(6 p^8 - 15 p^7 + 2 p^6 + 3 p^5 + 32 p^4 - 28 p^3 - 8 p^2 + 8)$. -/
theorem secondZagrebIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex =
      (1 / 2 : ℝ) * (6 * (p : ℝ) ^ 8 - 15 * (p : ℝ) ^ 7 + 2 * (p : ℝ) ^ 6 + 3 * (p : ℝ) ^ 5 +
        32 * (p : ℝ) ^ 4 - 28 * (p : ℝ) ^ 3 - 8 * (p : ℝ) ^ 2 + 8) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, -, hch1, hch2⟩ := prime_real_casts p
  rw [SimpleGraph.secondZagrebIndex_def, edgeDegreeSum_zeroDivisorGraph_modXPowFour,
    hc1, hc2, hc3, hc4, hc5, hch1, hch2]
  ring

/-- Factored polynomial formula for the second Zagreb index $M_2(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$M_2(G) = \frac{1}{2}(p - 1)(6 p^7 - 9 p^6 - 7 p^5 - 4 p^4 + 28 p^3 - 8 p - 8)$. -/
theorem secondZagrebIndex_zeroDivisorGraph_modXPowFour_factored (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex =
      (1 / 2 : ℝ) * ((p : ℝ) - 1) * (6 * (p : ℝ) ^ 7 - 9 * (p : ℝ) ^ 6 - 7 * (p : ℝ) ^ 5 -
        4 * (p : ℝ) ^ 4 + 28 * (p : ℝ) ^ 3 - 8 * (p : ℝ) - 8) := by
  rw [secondZagrebIndex_zeroDivisorGraph_modXPowFour]
  ring

/-- Real-valued edge cardinality of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$|E(G)| = \frac{1}{2}(p - 1)(3 p^3 - p^2 - 2 p - 2)$. -/
theorem card_edgeFinset_real_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card : ℝ) =
      (1 / 2 : ℝ) * ((p : ℝ) - 1) * (3 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 2 * (p : ℝ) - 2) := by
  obtain ⟨hc1, -, -, hc4, hc5, -, hch1, hch2⟩ := prime_real_casts p
  have h1 := edgeDegreeSum_zeroDivisorGraph_modXPowFour p (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [SimpleGraph.edgeDegreeSum_const, mul_one, hc1, hc4, hc5, hch1, hch2] at h1
  linarith

/-! ### 3. `p = 3` Benchmarks and Refutation of Johnson & Sankar's $M_2$ Formula -/

/-- The first Zagreb index of `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` equals `1616`. -/
theorem firstZagrebIndex_zeroDivisorGraph_modXPowFour_three :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).firstZagrebIndex = 1616 := by
  rw [firstZagrebIndex_zeroDivisorGraph_modXPowFour]
  norm_num

/-- The second Zagreb index of `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` equals `5260`. -/
theorem secondZagrebIndex_zeroDivisorGraph_modXPowFour_three :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).secondZagrebIndex = 5260 := by
  rw [secondZagrebIndex_zeroDivisorGraph_modXPowFour]
  norm_num

/-- At `p = 3`, the second Zagreb index (`5260`) of `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)`
differs from the `12 * (...)` expression (`144192`). -/
theorem secondZagrebIndex_modXPowFour_three_ne_johnson_printed :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).secondZagrebIndex ≠
      12 * (6 * (3 : ℝ) ^ 8 - 15 * (3 : ℝ) ^ 7 + 2 * (3 : ℝ) ^ 6 + 3 * (3 : ℝ) ^ 5 +
        32 * (3 : ℝ) ^ 4 + 28 * (3 : ℝ) ^ 3 - 8 * (3 : ℝ) ^ 2 - 8) := by
  rw [secondZagrebIndex_zeroDivisorGraph_modXPowFour_three]
  norm_num

/-- At `p = 3`, Johnson & Sankar's `1 / 2 * (...)` formula evaluates to `6008`, refuting equality
with the second Zagreb index `5260` of `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)`. -/
theorem secondZagrebIndex_modXPowFour_three_ne_johnson_half :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).secondZagrebIndex ≠
      (1 / 2 : ℝ) * (6 * (3 : ℝ) ^ 8 - 15 * (3 : ℝ) ^ 7 + 2 * (3 : ℝ) ^ 6 + 3 * (3 : ℝ) ^ 5 +
        32 * (3 : ℝ) ^ 4 + 28 * (3 : ℝ) ^ 3 - 8 * (3 : ℝ) ^ 2 - 8) := by
  have hjohnson :
      (1 / 2 : ℝ) * (6 * (3 : ℝ) ^ 8 - 15 * (3 : ℝ) ^ 7 + 2 * (3 : ℝ) ^ 6 + 3 * (3 : ℝ) ^ 5 +
        32 * (3 : ℝ) ^ 4 + 28 * (3 : ℝ) ^ 3 - 8 * (3 : ℝ) ^ 2 - 8) = 6008 := by norm_num
  rw [secondZagrebIndex_zeroDivisorGraph_modXPowFour_three, hjohnson]
  norm_num

/-- Universal refutation of Johnson & Sankar's `1 / 2 * (...)` formula for the second Zagreb index
of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` across primes `p`. -/
theorem not_forall_prime_johnson_secondZagrebIndex :
    ¬ ∀ (p : ℕ) [Fact p.Prime],
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex =
        (1 / 2 : ℝ) * (6 * (p : ℝ) ^ 8 - 15 * (p : ℝ) ^ 7 + 2 * (p : ℝ) ^ 6 + 3 * (p : ℝ) ^ 5 +
          32 * (p : ℝ) ^ 4 + 28 * (p : ℝ) ^ 3 - 8 * (p : ℝ) ^ 2 - 8) :=
  fun h ↦ secondZagrebIndex_modXPowFour_three_ne_johnson_half (h 3)

/-- Universal refutation of the `12 * (...)` second Zagreb expression on
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)` across primes `p`. -/
theorem not_forall_prime_johnson_secondZagrebIndex_printed :
    ¬ ∀ (p : ℕ) [Fact p.Prime],
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex =
        12 * (6 * (p : ℝ) ^ 8 - 15 * (p : ℝ) ^ 7 + 2 * (p : ℝ) ^ 6 + 3 * (p : ℝ) ^ 5 +
          32 * (p : ℝ) ^ 4 + 28 * (p : ℝ) ^ 3 - 8 * (p : ℝ) ^ 2 - 8) :=
  fun h ↦ secondZagrebIndex_modXPowFour_three_ne_johnson_printed (h 3)

/-! ### 4. Hansen–Vukičević Zagreb Ratio Inequality -/

/-- For every real `x ≥ 2`, the degree-`7` Zagreb comparison polynomial
$3 x^7 - 5 x^6 - 10 x^5 + 15 x^4 + 8 x^3 - 5 x^2 - 6 x - 2$ is bounded below by `14` (attained at
`x = 2`). -/
theorem fourteen_le_zagrebComparisonPoly_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    (14 : ℝ) ≤ 3 * x ^ 7 - 5 * x ^ 6 - 10 * x ^ 5 + 15 * x ^ 4 + 8 * x ^ 3 -
      5 * x ^ 2 - 6 * x - 2 := by
  set t : ℝ := x - 2
  have ht : 0 ≤ t := by linarith
  have hx_eq : x = t + 2 := by linarith
  rw [hx_eq]
  calc (14 : ℝ)
      ≤ 14 + (134 * t + 419 * t ^ 2 + 608 * t ^ 3 + 455 * t ^ 4 + 182 * t ^ 5 +
          37 * t ^ 6 + 3 * t ^ 7) := le_add_of_nonneg_right (by positivity)
    _ = 3 * (t + 2) ^ 7 - 5 * (t + 2) ^ 6 - 10 * (t + 2) ^ 5 + 15 * (t + 2) ^ 4 +
          8 * (t + 2) ^ 3 - 5 * (t + 2) ^ 2 - 6 * (t + 2) - 2 := by ring

/-- Strict positivity of $3 p^7 - 5 p^6 - 10 p^5 + 15 p^4 + 8 p^3 - 5 p^2 - 6 p - 2$ for every
natural number `p ≥ 2` (and hence every prime `p`). -/
theorem zagrebComparisonPoly_pos_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    (0 : ℝ) < 3 * (p : ℝ) ^ 7 - 5 * (p : ℝ) ^ 6 - 10 * (p : ℝ) ^ 5 + 15 * (p : ℝ) ^ 4 +
      8 * (p : ℝ) ^ 3 - 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) - 2 := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [fourteen_le_zagrebComparisonPoly_of_two_le hp_real]

/-- The degree-`7` Zagreb comparison polynomial is strictly increasing on `[2, ∞)`. -/
theorem zagrebComparisonPoly_strictMonoOn_Ici_two :
    StrictMonoOn
      (fun x : ℝ ↦ 3 * x ^ 7 - 5 * x ^ 6 - 10 * x ^ 5 + 15 * x ^ 4 + 8 * x ^ 3 -
        5 * x ^ 2 - 6 * x - 2)
      (Set.Ici 2) := by
  intro x hx y hy hxy
  dsimp only
  set a : ℝ := x - 2
  set d : ℝ := y - x
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hd : 0 < d := sub_pos.mpr hxy
  have hx_eq : x = a + 2 := by linarith
  have hy_eq : y = a + d + 2 := by linarith
  have hdiff :
      (3 * (a + d + 2) ^ 7 - 5 * (a + d + 2) ^ 6 - 10 * (a + d + 2) ^ 5 +
          15 * (a + d + 2) ^ 4 + 8 * (a + d + 2) ^ 3 - 5 * (a + d + 2) ^ 2 -
          6 * (a + d + 2) - 2) -
        (3 * (a + 2) ^ 7 - 5 * (a + 2) ^ 6 - 10 * (a + 2) ^ 5 + 15 * (a + 2) ^ 4 +
          8 * (a + 2) ^ 3 - 5 * (a + 2) ^ 2 - 6 * (a + 2) - 2) =
      134 * ((a + d) - a) + 419 * ((a + d) ^ 2 - a ^ 2) + 608 * ((a + d) ^ 3 - a ^ 3) +
        455 * ((a + d) ^ 4 - a ^ 4) + 182 * ((a + d) ^ 5 - a ^ 5) +
        37 * ((a + d) ^ 6 - a ^ 6) + 3 * ((a + d) ^ 7 - a ^ 7) := by ring
  have hpow : ∀ k : ℕ, 0 ≤ (a + d) ^ k - a ^ k := fun k ↦
    sub_nonneg.mpr (pow_le_pow_left₀ ha (by linarith) k)
  have hpos :
      0 < 134 * ((a + d) - a) + 419 * ((a + d) ^ 2 - a ^ 2) + 608 * ((a + d) ^ 3 - a ^ 3) +
        455 * ((a + d) ^ 4 - a ^ 4) + 182 * ((a + d) ^ 5 - a ^ 5) +
        37 * ((a + d) ^ 6 - a ^ 6) + 3 * ((a + d) ^ 7 - a ^ 7) := by
    have h2 := hpow 2; have h3 := hpow 3; have h4 := hpow 4
    have h5 := hpow 5; have h6 := hpow 6; have h7 := hpow 7
    linarith
  rw [hx_eq, hy_eq]
  linarith

/-- Cross-multiplied Zagreb difference identity on
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$M_2(G)\,|V(G)| - M_1(G)\,|E(G)| = \frac{1}{2}(p - 1)^2 p^2 (3 p^7 - 5 p^6 - 10 p^5 + 15 p^4 +
8 p^3 - 5 p^2 - 6 p - 2)$. -/
theorem secondZagreb_mul_card_sub_firstZagreb_mul_edges_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex *
        (Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) : ℝ) -
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).firstZagrebIndex *
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card : ℝ) =
      (1 / 2 : ℝ) * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ 2 *
        (3 * (p : ℝ) ^ 7 - 5 * (p : ℝ) ^ 6 - 10 * (p : ℝ) ^ 5 + 15 * (p : ℝ) ^ 4 +
          8 * (p : ℝ) ^ 3 - 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) - 2) := by
  obtain ⟨-, -, -, -, -, hc6, -, -⟩ := prime_real_casts p
  rw [secondZagrebIndex_zeroDivisorGraph_modXPowFour_factored,
    firstZagrebIndex_zeroDivisorGraph_modXPowFour,
    card_edgeFinset_real_zeroDivisorGraph_modXPowFour,
    card_nonZeroZeroDivisors_modXPowFour, hc6]
  ring

/-- Strict Hansen–Vukičević Zagreb ratio inequality on
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for every prime `p`:
$M_1(G) / |V(G)| < M_2(G) / |E(G)|$. -/
theorem firstZagrebIndex_div_card_lt_secondZagrebIndex_div_card_edges_modXPowFour
    (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).firstZagrebIndex /
        (Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) : ℝ) <
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex /
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card : ℝ) := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hv_pos : (0 : ℝ) < (Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (seven_le_card_nonZeroZeroDivisors_modXPowFour p))
  have he_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (seven_le_card_edgeFinset_zeroDivisorGraph_modXPowFour p))
  rw [div_lt_div_iff₀ hv_pos he_pos]
  have hdiff := secondZagreb_mul_card_sub_firstZagreb_mul_edges_modXPowFour p
  have hpoly := zagrebComparisonPoly_pos_of_two_le hp2
  have hp1_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hp_sq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  have hrhs_pos :
      (0 : ℝ) < (1 / 2 : ℝ) * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ 2 *
        (3 * (p : ℝ) ^ 7 - 5 * (p : ℝ) ^ 6 - 10 * (p : ℝ) ^ 5 + 15 * (p : ℝ) ^ 4 +
          8 * (p : ℝ) ^ 3 - 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) - 2) := by positivity
  linarith

/-- Hansen–Vukičević Zagreb ratio inequality $M_1(G) / |V(G)| \le M_2(G) / |E(G)|$ on
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for every prime `p`. -/
theorem firstZagrebIndex_div_card_le_secondZagrebIndex_div_card_edges_modXPowFour
    (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).firstZagrebIndex /
        (Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) : ℝ) ≤
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).secondZagrebIndex /
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card : ℝ) :=
  (firstZagrebIndex_div_card_lt_secondZagrebIndex_div_card_edges_modXPowFour p).le

/-- For every prime `p`, the zero-divisor graph `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`
satisfies the Hansen–Vukičević Zagreb ratio predicate `SimpleGraph.IsHansenVukicevic`. -/
theorem isHansenVukicevic_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsHansenVukicevic :=
  (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).isHansenVukicevic_def.mpr
    ⟨Nat.zero_lt_of_lt (seven_le_card_nonZeroZeroDivisors_modXPowFour p),
      Nat.zero_lt_of_lt (seven_le_card_edgeFinset_zeroDivisorGraph_modXPowFour p),
      firstZagrebIndex_div_card_le_secondZagrebIndex_div_card_edges_modXPowFour p⟩

/-! ### 5. Parametric and Classical Topological Indices & Fourth-Summand Counterexamples -/

/-- Repaired closed formula for the general Randić index $R_\alpha(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p` and real `α`, with fourth summand
$p^2 (p - 1)^2 ((p^3 - 2)(p - 1))^\alpha$. -/
theorem generalRandicIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalRandicIndex α =
      ((p - 1).choose 2 : ℝ) * (((p : ℝ) ^ 3 - 2) ^ 2) ^ α +
        ((p ^ 2 - p).choose 2 : ℝ) * (((p : ℝ) ^ 2 - 2) ^ 2) ^ α +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 2 - 2)) ^ α +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) * ((p : ℝ) - 1)) ^ α := by
  rw [(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalRandicIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p (fun x y ↦ (x * y) ^ α)
      (fun _ _ ↦ by rw [mul_comm]),
    ← sq ((p : ℝ) ^ 3 - 2), ← sq ((p : ℝ) ^ 2 - 2)]
  ring

/-- Repaired closed formula for the general sum-connectivity index $\chi_\alpha(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p` and real `α`, with fourth summand
$p^2 (p - 1)^2 ((p^3 - 2) + (p - 1))^\alpha$. -/
theorem generalSumConnectivityIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalSumConnectivityIndex α =
      ((p - 1).choose 2 : ℝ) * (2 * ((p : ℝ) ^ 3 - 2)) ^ α +
        ((p ^ 2 - p).choose 2 : ℝ) * (2 * ((p : ℝ) ^ 2 - 2)) ^ α +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) + ((p : ℝ) ^ 2 - 2)) ^ α +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) + ((p : ℝ) - 1)) ^ α := by
  rw [(SimpleGraph.zeroDivisorGraph
      (ModXPowFour p)).generalSumConnectivityIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p (fun x y ↦ (x + y) ^ α)
      (fun _ _ ↦ by rw [add_comm]),
    ← two_mul ((p : ℝ) ^ 3 - 2), ← two_mul ((p : ℝ) ^ 2 - 2)]
  ring

/-- Repaired closed formula for the general inverse sum indeg index $S_\alpha(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p` and real `α`, with fourth summand
$p^2 (p - 1)^2 \left(\frac{(p^3 - 2)(p - 1)}{(p^3 - 2) + (p - 1)}\right)^\alpha$. -/
theorem generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalInverseSumIndegIndex α =
      ((p - 1).choose 2 : ℝ) * (((p : ℝ) ^ 3 - 2) / 2) ^ α +
        ((p ^ 2 - p).choose 2 : ℝ) * (((p : ℝ) ^ 2 - 2) / 2) ^ α +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 2 - 2)) /
            (((p : ℝ) ^ 3 - 2) + ((p : ℝ) ^ 2 - 2))) ^ α +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) * ((p : ℝ) - 1)) /
            (((p : ℝ) ^ 3 - 2) + ((p : ℝ) - 1))) ^ α := by
  have hdu : (((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 3 - 2)) /
      (((p : ℝ) ^ 3 - 2) + ((p : ℝ) ^ 3 - 2)) = ((p : ℝ) ^ 3 - 2) / 2 :=
    (SimpleGraph.isiWeight_def _ _).symm.trans (SimpleGraph.isiWeight_self _)
  have hdv : (((p : ℝ) ^ 2 - 2) * ((p : ℝ) ^ 2 - 2)) /
      (((p : ℝ) ^ 2 - 2) + ((p : ℝ) ^ 2 - 2)) = ((p : ℝ) ^ 2 - 2) / 2 :=
    (SimpleGraph.isiWeight_def _ _).symm.trans (SimpleGraph.isiWeight_self _)
  rw [(SimpleGraph.zeroDivisorGraph
      (ModXPowFour p)).generalInverseSumIndegIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p (fun x y ↦ ((x * y) / (x + y)) ^ α)
      (fun _ _ ↦ by rw [mul_comm, add_comm]),
    hdu, hdv]
  ring

/-- Repaired closed formula for the general Sombor index $SO_\alpha(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p` and real `α`, with fourth summand
$p^2 (p - 1)^2 ((p^3 - 2)^2 + (p - 1)^2)^\alpha$. -/
theorem generalSomborIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalSomborIndex α =
      ((p - 1).choose 2 : ℝ) * (2 * ((p : ℝ) ^ 3 - 2) ^ 2) ^ α +
        ((p ^ 2 - p).choose 2 : ℝ) * (2 * ((p : ℝ) ^ 2 - 2) ^ 2) ^ α +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) ^ 2 + ((p : ℝ) ^ 2 - 2) ^ 2) ^ α +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ 3 - 2) ^ 2 + ((p : ℝ) - 1) ^ 2) ^ α := by
  rw [(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalSomborIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p (fun x y ↦ (x ^ 2 + y ^ 2) ^ α)
      (fun _ _ ↦ by rw [add_comm (_ ^ 2)]),
    ← two_mul (((p : ℝ) ^ 3 - 2) ^ 2), ← two_mul (((p : ℝ) ^ 2 - 2) ^ 2)]
  ring

/-- Closed formula for the classical Randić index $R(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`. -/
theorem randicIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).randicIndex =
      ((p - 1).choose 2 : ℝ) / ((p : ℝ) ^ 3 - 2) +
        ((p ^ 2 - p).choose 2 : ℝ) / ((p : ℝ) ^ 2 - 2) +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 /
          Real.sqrt (((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 2 - 2)) +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 /
          Real.sqrt (((p : ℝ) ^ 3 - 2) * ((p : ℝ) - 1)) := by
  obtain ⟨hdu, hdv, -⟩ := prime_degree_pos p
  rw [SimpleGraph.randicIndex_eq_degreeTopologicalIndex_randicWeight,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p
      SimpleGraph.randicWeight SimpleGraph.randicWeight_comm,
    SimpleGraph.randicWeight_self hdu.le, SimpleGraph.randicWeight_self hdv.le,
    SimpleGraph.randicWeight_def, SimpleGraph.randicWeight_def]
  ring

/-- Closed formula for the arithmetic-geometric index $AG(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`. -/
theorem agIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).agIndex =
      ((p - 1).choose 2 : ℝ) + ((p ^ 2 - p).choose 2 : ℝ) +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) + ((p : ℝ) ^ 2 - 2)) /
            (2 * Real.sqrt (((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 2 - 2)))) +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) + ((p : ℝ) - 1)) /
            (2 * Real.sqrt (((p : ℝ) ^ 3 - 2) * ((p : ℝ) - 1)))) := by
  obtain ⟨hdu, hdv, -⟩ := prime_degree_pos p
  rw [SimpleGraph.agIndex_def,
    degreeTopologicalIndex_zeroDivisorGraph_modXPowFour p
      SimpleGraph.agWeight SimpleGraph.agWeight_comm,
    SimpleGraph.agWeight_self hdu, SimpleGraph.agWeight_self hdv,
    SimpleGraph.agWeight_def, SimpleGraph.agWeight_def]
  ring

/-- Closed formula for the inverse sum indeg index $ISI(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`. -/
theorem isiIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).isiIndex =
      ((p - 1).choose 2 : ℝ) * (((p : ℝ) ^ 3 - 2) / 2) +
        ((p ^ 2 - p).choose 2 : ℝ) * (((p : ℝ) ^ 2 - 2) / 2) +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) * ((p : ℝ) ^ 2 - 2)) /
            (((p : ℝ) ^ 3 - 2) + ((p : ℝ) ^ 2 - 2))) +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 *
          ((((p : ℝ) ^ 3 - 2) * ((p : ℝ) - 1)) /
            (((p : ℝ) ^ 3 - 2) + ((p : ℝ) - 1))) := by
  rw [← (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalInverseSumIndegIndex_one,
    generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour]
  simp only [Real.rpow_one]

/-- Closed formula for the classical Sombor index $SO(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`. -/
theorem somborIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).somborIndex =
      ((p - 1).choose 2 : ℝ) * (Real.sqrt 2 * ((p : ℝ) ^ 3 - 2)) +
        ((p ^ 2 - p).choose 2 : ℝ) * (Real.sqrt 2 * ((p : ℝ) ^ 2 - 2)) +
        (p : ℝ) * ((p : ℝ) - 1) ^ 2 *
          Real.sqrt (((p : ℝ) ^ 3 - 2) ^ 2 + ((p : ℝ) ^ 2 - 2) ^ 2) +
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 *
          Real.sqrt (((p : ℝ) ^ 3 - 2) ^ 2 + ((p : ℝ) - 1) ^ 2) := by
  obtain ⟨hdu, hdv, -⟩ := prime_degree_pos p
  rw [← (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalSomborIndex_one_div_two,
    generalSomborIndex_zeroDivisorGraph_modXPowFour,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hdu.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hdv.le]

/-- Closed polynomial formula for the forgotten topological index $F(G)$ of
`G = SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`:
$F(G) = p^{10} - p^9 + p^8 - 7 p^7 + p^6 + 2 p^5 + 30 p^4 - 28 p^3 - 7 p^2 + 8$. -/
theorem forgottenIndex_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).forgottenIndex =
      (p : ℝ) ^ 10 - (p : ℝ) ^ 9 + (p : ℝ) ^ 8 - 7 * (p : ℝ) ^ 7 + (p : ℝ) ^ 6 +
        2 * (p : ℝ) ^ 5 + 30 * (p : ℝ) ^ 4 - 28 * (p : ℝ) ^ 3 - 7 * (p : ℝ) ^ 2 + 8 := by
  obtain ⟨-, -, -, -, -, -, hch1, hch2⟩ := prime_real_casts p
  rw [← (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).generalSomborIndex_one,
    generalSomborIndex_zeroDivisorGraph_modXPowFour, hch1, hch2]
  simp only [Real.rpow_one]
  ring

private lemma choose_two_modXPowFour_three :
    ((3 - 1).choose 2 : ℝ) = 1 ∧ ((3 ^ 2 - 3).choose 2 : ℝ) = 15 :=
  ⟨by exact_mod_cast (by decide : (3 - 1).choose 2 = 1),
    by exact_mod_cast (by decide : (3 ^ 2 - 3).choose 2 = 15)⟩

/-- Counterexample on `G = SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` at `α = 1`
($d_u = 25$, $d_v = 7$, $d_w = 2$): `G.generalRandicIndex 1 = 5260`, whereas the expression with
`(dv * dw) ^ α` in the fourth summand evaluates to `3964`. -/
theorem counterexample_generalRandicIndex_printed_fourth_term :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalRandicIndex 1 = 5260 ∧
      ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) ^ 2) ^ (1 : ℝ) +
        ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
        (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
        (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) ^ (1 : ℝ) =
          3964 ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalRandicIndex 1 ≠
        ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) ^ 2) ^ (1 : ℝ) +
          ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
          (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) ^ (1 : ℝ) := by
  obtain ⟨hch1, hch2⟩ := choose_two_modXPowFour_three
  have hG : (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalRandicIndex 1 = 5260 := by
    rw [SimpleGraph.generalRandicIndex_one, secondZagrebIndex_zeroDivisorGraph_modXPowFour_three]
  refine ⟨hG, ?_, ?_⟩
  · rw [hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hG, hch1, hch2]; simp only [Real.rpow_one]; norm_num

/-- Counterexample on `G = SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` at `α = 1`
($d_u = 25$, $d_v = 7$, $d_w = 2$): `G.generalSumConnectivityIndex 1 = 1616`, whereas the
expression with `(dv + dw) ^ α` in the fourth summand evaluates to `968`. -/
theorem counterexample_generalSumConnectivityIndex_printed_fourth_term :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSumConnectivityIndex 1 = 1616 ∧
      ((3 - 1).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 3 - 2)) ^ (1 : ℝ) +
        ((3 ^ 2 - 3).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
        (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
        (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 2 - 2) + ((3 : ℝ) - 1)) ^ (1 : ℝ) =
          968 ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSumConnectivityIndex 1 ≠
        ((3 - 1).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 3 - 2)) ^ (1 : ℝ) +
          ((3 ^ 2 - 3).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
          (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2)) ^ (1 : ℝ) +
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 2 - 2) + ((3 : ℝ) - 1)) ^ (1 : ℝ) := by
  obtain ⟨hch1, hch2⟩ := choose_two_modXPowFour_three
  have hG :
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSumConnectivityIndex 1 = 1616 := by
    rw [SimpleGraph.generalSumConnectivityIndex_one,
      firstZagrebIndex_zeroDivisorGraph_modXPowFour_three]
  refine ⟨hG, ?_, ?_⟩
  · rw [hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hG, hch1, hch2]; simp only [Real.rpow_one]; norm_num

/-- Counterexample on `G = SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` at `α = 1`
($d_u = 25$, $d_v = 7$, $d_w = 2$): `G.generalInverseSumIndegIndex 1 = 4735 / 24`, whereas the
fourth-summand expression with `(dv * dw / (dv + dw)) ^ α` (or `(dv * dw / (dv + 2)) ^ α`)
evaluates to `1493 / 8`. -/
theorem counterexample_generalInverseSumIndegIndex_printed_fourth_term :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalInverseSumIndegIndex 1 = 4735 / 24 ∧
      ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) / 2) ^ (1 : ℝ) +
        ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) / 2) ^ (1 : ℝ) +
        (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 *
          ((((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) /
            (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2))) ^ (1 : ℝ) +
        (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 *
          ((((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) /
            (((3 : ℝ) ^ 2 - 2) + ((3 : ℝ) - 1))) ^ (1 : ℝ) = 1493 / 8 ∧
      ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) / 2) ^ (1 : ℝ) +
        ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) / 2) ^ (1 : ℝ) +
        (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 *
          ((((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) /
            (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2))) ^ (1 : ℝ) +
        (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 *
          ((((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) /
            (((3 : ℝ) ^ 2 - 2) + 2)) ^ (1 : ℝ) = 1493 / 8 ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalInverseSumIndegIndex 1 ≠
        ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) / 2) ^ (1 : ℝ) +
          ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) / 2) ^ (1 : ℝ) +
          (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 *
            ((((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) /
              (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2))) ^ (1 : ℝ) +
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 *
            ((((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) /
              (((3 : ℝ) ^ 2 - 2) + ((3 : ℝ) - 1))) ^ (1 : ℝ) ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalInverseSumIndegIndex 1 ≠
        ((3 - 1).choose 2 : ℝ) * (((3 : ℝ) ^ 3 - 2) / 2) ^ (1 : ℝ) +
          ((3 ^ 2 - 3).choose 2 : ℝ) * (((3 : ℝ) ^ 2 - 2) / 2) ^ (1 : ℝ) +
          (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 *
            ((((3 : ℝ) ^ 3 - 2) * ((3 : ℝ) ^ 2 - 2)) /
              (((3 : ℝ) ^ 3 - 2) + ((3 : ℝ) ^ 2 - 2))) ^ (1 : ℝ) +
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 *
            ((((3 : ℝ) ^ 2 - 2) * ((3 : ℝ) - 1)) /
              (((3 : ℝ) ^ 2 - 2) + 2)) ^ (1 : ℝ) := by
  obtain ⟨hch1, hch2⟩ := choose_two_modXPowFour_three
  have hG :
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalInverseSumIndegIndex 1 =
        4735 / 24 := by
    rw [generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour, hch1, hch2]
    simp only [Real.rpow_one]; norm_num
  refine ⟨hG, ?_, ?_, ?_, ?_⟩
  · rw [hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hG, hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hG, hch1, hch2]; simp only [Real.rpow_one]; norm_num

/-- Counterexample on `G = SimpleGraph.zeroDivisorGraph (ModXPowFour 3)` at `α = 1`
($d_u = 25$, $d_v = 7$, $d_w = 2$): `G.generalSomborIndex 1 = 33452`, whereas the expression with
`(dv ^ 2 + dw ^ 2) ^ α` in the fourth summand evaluates to `12716`. -/
theorem counterexample_generalSomborIndex_printed_fourth_term :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSomborIndex 1 = 33452 ∧
      ((3 - 1).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 3 - 2) ^ 2) ^ (1 : ℝ) +
        ((3 ^ 2 - 3).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
        (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) ^ 2 + ((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
        (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 2 - 2) ^ 2 + ((3 : ℝ) - 1) ^ 2) ^ (1 : ℝ) =
          12716 ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSomborIndex 1 ≠
        ((3 - 1).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 3 - 2) ^ 2) ^ (1 : ℝ) +
          ((3 ^ 2 - 3).choose 2 : ℝ) * (2 * ((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
          (3 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (((3 : ℝ) ^ 3 - 2) ^ 2 + ((3 : ℝ) ^ 2 - 2) ^ 2) ^ (1 : ℝ) +
          (3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2 *
            (((3 : ℝ) ^ 2 - 2) ^ 2 + ((3 : ℝ) - 1) ^ 2) ^ (1 : ℝ) := by
  obtain ⟨hch1, hch2⟩ := choose_two_modXPowFour_three
  have hG : (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).generalSomborIndex 1 = 33452 := by
    rw [SimpleGraph.generalSomborIndex_one, forgottenIndex_zeroDivisorGraph_modXPowFour]
    norm_num
  refine ⟨hG, ?_, ?_⟩
  · rw [hch1, hch2]; simp only [Real.rpow_one]; norm_num
  · rw [hG, hch1, hch2]; simp only [Real.rpow_one]; norm_num

end Papers.arxiv_2401_02554
