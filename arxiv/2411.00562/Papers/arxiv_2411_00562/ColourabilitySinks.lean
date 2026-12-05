module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00562.CountingNonColourable
public import PaperLib.Combinatorics.Words.DeBruijn

/-!
# Colourability Sources, Sinks, and the Colourable De Bruijn Subdigraph

Characterization, symmetry properties, sign-propagation identities, exact enumeration, and the
canonical de Bruijn subdigraph bridge for colourability sinks and colourability sources of binary
strings, formalizing Section 6 and the de Bruijn graph results of Jonathan Garbe, *An alternating
colouring function on strings* (`arXiv:2411.00562v1`) under standard Lean axioms.

## Main declarations

* `IsColourableSink`, `isColourableSink_def`, `isColourableSink_iff`,
  `instDecidableIsColourableSink`, `isColourableSink_iff_xi_eq_zero`,
  `IsColourableSource`, `isColourableSource_def`, `isColourableSource_iff`,
  `instDecidableIsColourableSource`, `isColourableSource_iff_xi_eq_zero`: predicates for
  colourability sinks ($w \mathbf{0}, w \mathbf{1}$ non-colourable) and colourability sources
  ($\mathbf{0} w, \mathbf{1} w$ non-colourable), decidability instances, and $\xi = 0$ criteria.
* `isColourableSink_nil`, `isColourableSource_nil`, `isColourableSink_wordComp_iff`,
  `isColourableSource_wordComp_iff`, `isColourableSink_wordRev_iff`,
  `isColourableSource_wordRev_iff`, `isColourableSink_five_witness`,
  `isColourableSource_five_witness`: the trivial sink and source $\varepsilon$, bitwise-complement
  invariance, reversal duality between sinks and sources, and minimal-length non-trivial witnesses
  $\mathbf{00110}$ and $\mathbf{01100}$ of length `5`.
* `sinkCount`, `sinkCount_def`, `sourceCount`, `sourceCount_def`, `sinkCount_eq_sourceCount`:
  the counts $S_n$ of colourability sinks and colourability sources in $\{0, 1\}^n$ and their
  equality for every $n \in \mathbb{N}$.
* `isColourableWord_cons_of_isColourableSink`, `isColourableWord_concat_of_isColourableSource`,
  `empty_sink_source_not_colourable_counterexample`,
  `isColourableSink_and_isColourableSource_iff`: colourability of $\mathbf{0} w, \mathbf{1} w$ for
  every non-trivial sink $w \ne \varepsilon$ (and $w \mathbf{0}, w \mathbf{1}$ for every
  non-trivial source), the boundary counterexample at $w = \varepsilon$, and uniqueness of
  $\varepsilon$ as both a sink and a source.
* `isColourableWord_of_isColourableSink`, `isColourableWord_of_isColourableSource`: every
  non-trivial colourability sink or source is itself colourable.
* `xi_cons_of_isColourableSink`, `phi_cons_of_isColourableSink`, `psi_cons_of_isColourableSink`,
  `xi_concat_of_isColourableSource`, `phi_concat_of_isColourableSource`,
  `psi_concat_of_isColourableSource`, `empty_sink_source_phi_counterexample`: evaluation of
  $\xi$, $\phi$, and $\psi$ on left extensions of sinks and right extensions of sources, together
  with the $\phi$ boundary counterexample at $w = \varepsilon$.
* `psi_concat_false_eq_psi_concat_true`, `psi_false_cons_eq_psi_true_cons`,
  `psi_cons_eq_phi_of_odd`, `psi_concat_eq_neg_phi_of_odd`: equality of outgoing colours
  $\psi(w \mathbf{0}) = \psi(w \mathbf{1})$ whenever both outgoing extensions are colourable,
  equality of incoming colours $\psi(\mathbf{0} w) = \psi(\mathbf{1} w)$ whenever both incoming
  extensions are colourable, and identification with $\phi(w)$ for odd-length strings.
* `not_isColourableSink_of_ne_nil_of_length_le_four`,
  `not_isColourableSource_of_ne_nil_of_length_le_four`, `sinkCount_zero`, `sinkCount_one`,
  `sinkCount_two`, `sinkCount_three`, `sinkCount_four`: absence of non-trivial sinks and sources
  of length at most `4`.
* `sinkCount_eq_nonColourableCount_sub_four`, `sinkCount_cast_int`,
  `sourceCount_eq_nonColourableCount_sub_four`, `sourceCount_cast_int`, `table_sinkCount`: exact
  formula $S_n = K_n - 4$ for all $n \ge 3$ and tabulated values for $0 \le n \le 11$.
* `colourableDeBruijnDigraph`, `colourableDeBruijnDigraph_adj`,
  `colourableDeBruijnDigraph_le_deBruijnDigraph`, `colourableDeBruijnDigraph_adj_iff_of_pos`,
  `instDecidableRelColourableDeBruijnAdj`, `forall_not_colourableDeBruijnDigraph_adj_right_iff`,
  `forall_not_colourableDeBruijnDigraph_adj_left_iff`,
  `exists_colourableDeBruijnDigraph_adj_of_pos`, `card_colourableDeBruijn_sinks`,
  `card_colourableDeBruijn_sources`: the colourable-edge subdigraph of `deBruijnDigraph Bool n`,
  graph-theoretic sink/source characterizations, absence of isolated vertices for $n \ge 1$, and
  exact count $K_n - 4$ of graph sinks and graph sources for $n \ge 3$.

## Source correspondence

Corresponds to `chapters/content.tex`, Section 6
(*Colourability sources and sinks*, lines 2090–2384) and Abstract (`chapters/abstract.tex`,
line 5):
* Definition of colourability sink and source (lines 2092–2095): `IsColourableSink`,
  `IsColourableSource`, `isColourableSink_nil`, `isColourableSource_nil`,
  `isColourableSink_five_witness`, `isColourableSource_five_witness`.
* Observation 6.0 (`\label{observ:reversesource}`, lines 2097–2099):
  `isColourableSink_wordRev_iff`, `isColourableSource_wordRev_iff`.
* Corollary 6.1 (lines 2105–2110): `sinkCount`, `sourceCount`, `sinkCount_eq_sourceCount`.
* Lemma 6.2 (`\label{lemma:xi0wxi1wsink}`, lines 2112–2117):
  `isColourableWord_cons_of_isColourableSink`, `isColourableWord_concat_of_isColourableSource`,
  `empty_sink_source_not_colourable_counterexample` (see *Source discrepancies* below).
* Corollary 6.3 (`\label{corll:sinksource}`, lines 2119–2124) and Remark (lines 2126–2128):
  `isColourableSink_and_isColourableSource_iff`, `exists_colourableDeBruijnDigraph_adj_of_pos`.
* Lemma 6.4 (`\label{lemma:sinkcol}`, lines 2130–2167) and Corollary 6.5
  (`\label{corll:sourcecol}`, lines 2169–2174): `isColourableWord_of_isColourableSink`,
  `isColourableWord_of_isColourableSource`.
* Lemma 6.6 (`\label{lemma:sinksourcexipsi}`, `\label{eq:xi0sinkxi1sink}`–
  `\label{eq:psisource0psisource1}`, lines 2176–2255): `xi_cons_of_isColourableSink`,
  `phi_cons_of_isColourableSink`, `psi_cons_of_isColourableSink`,
  `xi_concat_of_isColourableSource`, `phi_concat_of_isColourableSource`,
  `psi_concat_of_isColourableSource`, `empty_sink_source_phi_counterexample` (see *Source
  discrepancies*
  below).
* Theorem 6.7 (`\label{thrm:psiw0psiw1}`, lines 2257–2275) and Remark (lines 2292–2294):
  `psi_concat_false_eq_psi_concat_true`, `psi_false_cons_eq_psi_true_cons`,
  `psi_cons_eq_phi_of_odd`, `psi_concat_eq_neg_phi_of_odd`.
* Observation 6.8 (lines 2296–2298): `not_isColourableSink_of_ne_nil_of_length_le_four`,
  `not_isColourableSource_of_ne_nil_of_length_le_four`, `sinkCount_zero` through `sinkCount_four`.
* Theorem 6.9 and Table 5 (`\label{thrm:Sn}`, lines 2300–2380):
  `sinkCount_eq_nonColourableCount_sub_four`, `sinkCount_cast_int`,
  `sourceCount_eq_nonColourableCount_sub_four`, `sourceCount_cast_int`, `table_sinkCount`.
* Abstract (line 5) and Remark (lines 2126–2128) de Bruijn graph formulation:
  `colourableDeBruijnDigraph`, `forall_not_colourableDeBruijnDigraph_adj_right_iff`,
  `forall_not_colourableDeBruijnDigraph_adj_left_iff`,
  `exists_colourableDeBruijnDigraph_adj_of_pos`, `card_colourableDeBruijn_sinks`,
  `card_colourableDeBruijn_sources`.

## Formalization Notes

* **Erratum #2 — Boundary behaviour at the empty string $w = \varepsilon$ in Lemma 6.2
  (`\label{lemma:xi0wxi1wsink}`, `arXiv:2411.00562v1`, lines 2112–2117)**: Section 6 explicitly
  includes $\varepsilon$ among colourability sinks and sources as the trivial colourability sink
  and source (line 2094, and again in Corollary 6.3, line 2120). Lemma 6.2 writes $w \in \{0, 1\}^*$
  without restricting to non-trivial ($w \ne \varepsilon$) sinks and sources, whereas its proof
  invokes $\xi(\mathbf{0}^i \mathbf{1}^j) \ne 0$ at $i = \# w$, which requires $\# w \ge 1$: at
  $w = \varepsilon$, $\mathbf{0} \varepsilon = \varepsilon \mathbf{0} = \mathbf{0}$ and
  $\mathbf{1} \varepsilon = \varepsilon \mathbf{1} = \mathbf{1}$ satisfy $\psi(\mathbf{0}) =
  \psi(\mathbf{1}) = 0$ and are therefore not colourable
  (`empty_sink_source_not_colourable_counterexample`). Adding `w ≠ []` yields the sharp repaired
  statements `isColourableWord_cons_of_isColourableSink` and
  `isColourableWord_concat_of_isColourableSource` (matching Corollary 6.3's proof on line 2123,
  which explicitly applies Lemma 6.2 to *non-trivial* sinks).
* **Erratum #3 — Statement discrepancies at $w = \varepsilon$ in Lemma 6.6 equations `(6-1)` and
  `(6-4)` (`\label{eq:phi0sinkphi1sink}`, `arXiv:2411.00562v1`,
  lines 2176–2210)**: Lemma 6.6 states `(6-0)`–`(6-5)` for arbitrary sinks and sources
  $w \in \{0, 1\}^*$. Equations `(6-0)`, `(6-2)`, `(6-3)`, and `(6-5)` hold unconditionally for
  every $w \in \{0, 1\}^*$, including $w = \varepsilon$ where both sides vanish
  (`xi_cons_of_isColourableSink`, `psi_cons_of_isColourableSink`,
  `xi_concat_of_isColourableSource`, `psi_concat_of_isColourableSource`). By contrast, at the
  trivial sink/source $w = \varepsilon$, one has $\phi(\mathbf{0}) = -1$, $\phi(\mathbf{1}) = 1$,
  and $\phi(\varepsilon) = 0$, so $\phi(\mathbf{0} \varepsilon) = \phi(\mathbf{1} \varepsilon) =
  \phi(\varepsilon)$ and $\phi(\varepsilon \mathbf{0}) = \phi(\varepsilon \mathbf{1}) =
  -\phi(\varepsilon)$ do not hold (`empty_sink_source_phi_counterexample`). Restricting `(6-1)`
  and `(6-4)` to non-trivial sinks and sources (`w ≠ []`) gives the sharp identities
  `phi_cons_of_isColourableSink` and `phi_concat_of_isColourableSource`.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Colourability Sinks and Sources, Symmetries, and Minimal Witnesses -/

/-- A binary string `w` is a *colourability sink* if neither `w ++ [false]` nor `w ++ [true]` is
colourable. -/
def IsColourableSink (w : List Bool) : Prop :=
  ¬ IsColourableWord (w ++ [false]) ∧ ¬ IsColourableWord (w ++ [true])

/-- Definitional unfolding of `IsColourableSink`. -/
theorem isColourableSink_def (w : List Bool) :
    IsColourableSink w =
      (¬ IsColourableWord (w ++ [false]) ∧ ¬ IsColourableWord (w ++ [true])) := rfl

/-- Logical characterization of `IsColourableSink`. -/
@[grind =] theorem isColourableSink_iff {w : List Bool} :
    IsColourableSink w ↔
      ¬ IsColourableWord (w ++ [false]) ∧ ¬ IsColourableWord (w ++ [true]) := Iff.rfl

/-- Computable `Decidable` instance for `IsColourableSink`. -/
instance instDecidableIsColourableSink (w : List Bool) : Decidable (IsColourableSink w) :=
  inferInstanceAs (Decidable (¬ IsColourableWord (w ++ [false]) ∧ ¬ IsColourableWord (w ++ [true])))

/-- `IsColourableSink w` holds if and only if `xi (w ++ [false]) = 0` and `xi (w ++ [true]) = 0`. -/
theorem isColourableSink_iff_xi_eq_zero {w : List Bool} :
    IsColourableSink w ↔ xi (w ++ [false]) = 0 ∧ xi (w ++ [true]) = 0 := by
  rw [isColourableSink_iff, isColourableWord_iff_xi_ne_zero, isColourableWord_iff_xi_ne_zero,
    not_not, not_not]

/-- A binary string `w` is a *colourability source* if neither `false :: w` nor `true :: w` is
colourable. -/
def IsColourableSource (w : List Bool) : Prop :=
  ¬ IsColourableWord (false :: w) ∧ ¬ IsColourableWord (true :: w)

/-- Definitional unfolding of `IsColourableSource`. -/
theorem isColourableSource_def (w : List Bool) :
    IsColourableSource w =
      (¬ IsColourableWord (false :: w) ∧ ¬ IsColourableWord (true :: w)) := rfl

/-- Logical characterization of `IsColourableSource`. -/
@[grind =] theorem isColourableSource_iff {w : List Bool} :
    IsColourableSource w ↔
      ¬ IsColourableWord (false :: w) ∧ ¬ IsColourableWord (true :: w) := Iff.rfl

/-- Computable `Decidable` instance for `IsColourableSource`. -/
instance instDecidableIsColourableSource (w : List Bool) : Decidable (IsColourableSource w) :=
  inferInstanceAs (Decidable (¬ IsColourableWord (false :: w) ∧ ¬ IsColourableWord (true :: w)))

/-- `IsColourableSource w` holds if and only if `xi (false :: w) = 0` and `xi (true :: w) = 0`. -/
theorem isColourableSource_iff_xi_eq_zero {w : List Bool} :
    IsColourableSource w ↔ xi (false :: w) = 0 ∧ xi (true :: w) = 0 := by
  rw [isColourableSource_iff, isColourableWord_iff_xi_ne_zero, isColourableWord_iff_xi_ne_zero,
    not_not, not_not]

/-- The empty string `[]` is the trivial colourability sink. -/
@[simp, grind .] theorem isColourableSink_nil : IsColourableSink [] := by
  rw [isColourableSink_iff]
  simp

/-- The empty string `[]` is the trivial colourability source. -/
@[simp, grind .] theorem isColourableSource_nil : IsColourableSource [] := by
  rw [isColourableSource_iff]
  simp

/-- Bitwise complement preserves `IsColourableSink` in both directions. -/
@[simp, grind =] theorem isColourableSink_wordComp_iff {w : List Bool} :
    IsColourableSink (wordComp w) ↔ IsColourableSink w := by
  have h0 : wordComp w ++ [false] = wordComp (w ++ [true]) := by simp
  have h1 : wordComp w ++ [true] = wordComp (w ++ [false]) := by simp
  rw [isColourableSink_iff, isColourableSink_iff, h0, h1,
    isColourableWord_wordComp_iff, isColourableWord_wordComp_iff, and_comm]

/-- Bitwise complement preserves `IsColourableSource` in both directions. -/
@[simp, grind =] theorem isColourableSource_wordComp_iff {w : List Bool} :
    IsColourableSource (wordComp w) ↔ IsColourableSource w := by
  have h0 : false :: wordComp w = wordComp (true :: w) := by simp
  have h1 : true :: wordComp w = wordComp (false :: w) := by simp
  rw [isColourableSource_iff, isColourableSource_iff, h0, h1,
    isColourableWord_wordComp_iff, isColourableWord_wordComp_iff, and_comm]

/-- Reversing a binary string interchanges colourability sinks and colourability sources:
`wordRev w` is a colourability sink if and only if `w` is a colourability source. -/
@[simp, grind =] theorem isColourableSink_wordRev_iff {w : List Bool} :
    IsColourableSink (wordRev w) ↔ IsColourableSource w := by
  rw [isColourableSink_iff, isColourableSource_iff, ← wordRev_cons, ← wordRev_cons,
    isColourableWord_wordRev_iff, isColourableWord_wordRev_iff]

/-- Reversing a binary string interchanges colourability sources and colourability sinks:
`wordRev w` is a colourability source if and only if `w` is a colourability sink. -/
@[simp, grind =] theorem isColourableSource_wordRev_iff {w : List Bool} :
    IsColourableSource (wordRev w) ↔ IsColourableSink w := by
  rw [← isColourableSink_wordRev_iff, wordRev_wordRev]

/-- Non-vacuity witness at minimal non-trivial length `5`: `[false, false, true, true, false]`
($\mathbf{00110}$) is a nonempty binary string of length `5` that is a colourability sink. -/
theorem isColourableSink_five_witness :
    [false, false, true, true, false] ≠ [] ∧
      [false, false, true, true, false].length = 5 ∧
      IsColourableSink [false, false, true, true, false] := by
  refine ⟨List.cons_ne_nil _ _, rfl, isColourableSink_iff.2 ⟨?_, ?_⟩⟩
  · rw [isColourableWord_iff_xi_ne_zero, not_not]
    exact xi_eq_zero_of_palindrome (palindrome_iff_wordRev_eq.2 rfl)
  · exact not_isColourableWord_and_not_palindrome_length_six.2.2

/-- Non-vacuity witness at minimal non-trivial length `5`: `[false, true, true, false, false]`
($\mathbf{01100}$) is a nonempty binary string of length `5` that is a colourability source. -/
theorem isColourableSource_five_witness :
    [false, true, true, false, false] ≠ [] ∧
      [false, true, true, false, false].length = 5 ∧
      IsColourableSource [false, true, true, false, false] := by
  refine ⟨List.cons_ne_nil _ _, rfl, ?_⟩
  have hrev : wordRev [false, true, true, false, false] = [false, false, true, true, false] := by
    simp
  rw [← isColourableSink_wordRev_iff, hrev]
  exact isColourableSink_five_witness.2.2

/-! ### 2. Sink and Source Counts and Reversal Equinumerosity -/

/-- The number $S_n = \#\{w \in \{0, 1\}^n \mid w \text{ is a colourability sink}\}$ of
colourability sinks of length `n`. -/
def sinkCount (n : ℕ) : ℕ :=
  ((wordsOfLength n).filter IsColourableSink).card

/-- Definitional unfolding of `sinkCount`. -/
theorem sinkCount_def (n : ℕ) :
    sinkCount n = ((wordsOfLength n).filter IsColourableSink).card := rfl

/-- The number of colourability sources in $\{0, 1\}^n$. -/
def sourceCount (n : ℕ) : ℕ :=
  ((wordsOfLength n).filter IsColourableSource).card

/-- Definitional unfolding of `sourceCount`. -/
theorem sourceCount_def (n : ℕ) :
    sourceCount n = ((wordsOfLength n).filter IsColourableSource).card := rfl

/-- For every `n : ℕ`, there are equally many colourability sinks and colourability sources of
length `n`. -/
theorem sinkCount_eq_sourceCount (n : ℕ) : sinkCount n = sourceCount n := by
  rw [sinkCount_def, sourceCount_def, ← card_filter_wordRev_wordsOfLength n IsColourableSink]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ isColourableSink_wordRev_iff

/-! ### 3. Opposite-End Colourability, Non-Overlap, and Colourability of Non-Trivial Sinks -/

private theorem false_cons_colourable_of_isColourableSink {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSink w) : IsColourableWord (false :: w) := by
  obtain ⟨hr0, hr1⟩ := isColourableSink_iff_xi_eq_zero.1 hs
  rw [isColourableWord_iff_xi_ne_zero]
  intro hl0
  set v := false :: (w ++ [false])
  have hv_ne : v ≠ [] := List.cons_ne_nil _ _
  have hw0_ne : w ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)
  have hlv : leftPrefix v = false :: w := by
    rw [leftPrefix_cons_of_ne_nil false hw0_ne, leftPrefix_concat]
  have hrv : rightSuffix v = w ++ [false] := rightSuffix_cons false (w ++ [false])
  have hnot0 : ¬ IsPosEvenAltZero v := by
    intro h0
    obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have hv_pos : 0 < v.length := List.length_pos_iff.2 hv_ne
    rw [altZero_of_even_pos hev hv_pos] at heq
    have htail : [false] = [true] := by
      have hv_eq : v = (false :: w) ++ [false] := List.cons_append.symm
      rw [hv_eq] at heq
      exact List.append_inj_right' heq rfl
    simp at htail
  have hnot1 : ¬ IsPosEvenAltOne v := by
    intro h1
    obtain ⟨_, _, heq⟩ := isPosEvenAltOne_iff.1 h1
    have hget := congrArg (·[0]?) heq
    have hv_pos : 0 < v.length := List.length_pos_iff.2 hv_ne
    rw [List.getElem?_eq_getElem hv_pos,
      List.getElem?_eq_getElem (by rw [length_altOne]; exact hv_pos),
      getElem_altOne] at hget
    simp [v] at hget
  have hxi_v : xi v = 0 :=
    (xi_eq_zero_iff hv_ne).2 ⟨hnot0, hnot1, by rw [hlv, hrv, hl0, hr0, neg_zero]⟩
  have hconst : IsConstWord v :=
    isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hv_ne (by rw [hlv, hl0])
      (by rw [hrv, hr0]) hxi_v
  have hv_zero : v = allZero v.length := by
    rcases isConstWord_iff.1 hconst with hz | ho
    · exact hz
    · exfalso
      have hget := congrArg (·[0]?) ho
      have hv_pos : 0 < v.length := List.length_pos_iff.2 hv_ne
      rw [List.getElem?_eq_getElem hv_pos,
        List.getElem?_eq_getElem (by rw [length_allOne]; exact hv_pos),
        getElem_allOne] at hget
      simp [v] at hget
  have hw_zero : w = allZero w.length := by
    have hm := congrArg middleInfix hv_zero
    simp only [v, middleInfix_cons_concat, middleInfix_allZero, List.length_cons,
      List.length_append, List.length_nil] at hm
    simpa using hm
  have hxi_w1 : xi (w ++ [true]) = 1 := by
    have h1 : ([true] : List Bool) = allOne 1 := by rw [allOne_succ, allOne_zero]
    conv_lhs => rw [hw_zero, h1]
    exact xi_allZero_append_allOne (List.length_pos_iff.2 hw) le_rfl
  omega

/-- For every non-trivial colourability sink `w` (`w ≠ []`), both `false :: w` and `true :: w` are
colourable. -/
theorem isColourableWord_cons_of_isColourableSink {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSink w) :
    IsColourableWord (false :: w) ∧ IsColourableWord (true :: w) := by
  refine ⟨false_cons_colourable_of_isColourableSink hw hs, ?_⟩
  have hc : IsColourableWord (false :: wordComp w) :=
    false_cons_colourable_of_isColourableSink (wordComp_eq_nil_iff.not.2 hw)
      (isColourableSink_wordComp_iff.2 hs)
  have heq : false :: wordComp w = wordComp (true :: w) := by simp
  rw [heq, isColourableWord_wordComp_iff] at hc
  exact hc

/-- For every non-trivial colourability source `w` (`w ≠ []`), both `w ++ [false]` and
`w ++ [true]` are colourable. -/
theorem isColourableWord_concat_of_isColourableSource {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSource w) :
    IsColourableWord (w ++ [false]) ∧ IsColourableWord (w ++ [true]) := by
  obtain ⟨h0, h1⟩ := isColourableWord_cons_of_isColourableSink
    (wordRev_eq_nil_iff.not.2 hw) (isColourableSink_wordRev_iff.2 hs)
  rw [← wordRev_concat, isColourableWord_wordRev_iff] at h0 h1
  exact ⟨h0, h1⟩

/-- Boundary counterexample at `w = []`: the empty string is both a colourability sink and a
colourability source, yet `false :: []`, `true :: []`, `[] ++ [false]`, and `[] ++ [true]` are all
non-colourable. -/
theorem empty_sink_source_not_colourable_counterexample :
    IsColourableSink [] ∧ ¬ (IsColourableWord (false :: []) ∧ IsColourableWord (true :: [])) ∧
      IsColourableSource [] ∧
      ¬ (IsColourableWord ([] ++ [false]) ∧ IsColourableWord ([] ++ [true])) := by
  simp

/-- The empty string `[]` is the unique binary string that is simultaneously a colourability sink
and a colourability source. -/
theorem isColourableSink_and_isColourableSource_iff {w : List Bool} :
    IsColourableSink w ∧ IsColourableSource w ↔ w = [] := by
  refine ⟨fun ⟨hsink, hsrc⟩ ↦ ?_, ?_⟩
  · by_contra hw
    exact (isColourableSource_iff.1 hsrc).1 (isColourableWord_cons_of_isColourableSink hw hsink).1
  · rintro rfl
    exact ⟨isColourableSink_nil, isColourableSource_nil⟩

private theorem eq_allZero_of_xi_eq_zero_of_xi_concat_false_eq_zero {w : List Bool}
    (hxi : xi w = 0) (hr0 : xi (w ++ [false]) = 0) : w = allZero w.length := by
  set u := w ++ [false]
  have hu_ne : u ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)
  have hlu : leftPrefix u = w := leftPrefix_concat w false
  have hsum : xi (leftPrefix u) = -xi (rightSuffix u) := ((xi_eq_zero_iff hu_ne).1 hr0).2.2
  have hru0 : xi (rightSuffix u) = 0 := by rw [hlu, hxi] at hsum; omega
  have hconst : IsConstWord u :=
    isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hu_ne (by rw [hlu, hxi]) hru0 hr0
  rcases isConstWord_iff.1 hconst with hz | ho
  · have hl := congrArg leftPrefix hz
    simp only [u, leftPrefix_concat, leftPrefix_allZero, List.length_append,
      List.length_singleton, Nat.add_sub_cancel] at hl
    exact hl
  · exfalso
    have ho' : w ++ [false] = allOne w.length ++ [true] := by
      simpa only [u, List.length_append, List.length_singleton, ← allOne_concat] using ho
    have htail := List.append_inj_right' ho' rfl
    simp at htail

/-- Every non-trivial colourability sink `w` (`w ≠ []`) is itself colourable. -/
theorem isColourableWord_of_isColourableSink {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSink w) : IsColourableWord w := by
  obtain ⟨hr0, hr1⟩ := isColourableSink_iff_xi_eq_zero.1 hs
  rw [isColourableWord_iff_xi_ne_zero]
  intro hxi
  have hz : w = allZero w.length := eq_allZero_of_xi_eq_zero_of_xi_concat_false_eq_zero hxi hr0
  have hc_xi : xi (wordComp w) = 0 := by rw [xi_wordComp, hxi, neg_zero]
  have hc_r0 : xi (wordComp w ++ [false]) = 0 := by
    have heq : wordComp w ++ [false] = wordComp (w ++ [true]) := by simp
    rw [heq, xi_wordComp, hr1, neg_zero]
  have hcz : wordComp w = allZero (wordComp w).length :=
    eq_allZero_of_xi_eq_zero_of_xi_concat_false_eq_zero hc_xi hc_r0
  have ho : w = allOne w.length := by
    have hc := congrArg wordComp hcz
    simpa only [wordComp_wordComp, length_wordComp, wordComp_allZero] using hc
  exact allZero_ne_allOne_of_pos (List.length_pos_iff.2 hw) (hz.symm.trans ho)

/-- Every non-trivial colourability source `w` (`w ≠ []`) is itself colourable. -/
theorem isColourableWord_of_isColourableSource {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSource w) : IsColourableWord w := by
  rw [← isColourableWord_wordRev_iff]
  exact isColourableWord_of_isColourableSink (wordRev_eq_nil_iff.not.2 hw)
    (isColourableSink_wordRev_iff.2 hs)

/-! ### 4. Sign Propagation on Extensions of Sinks and Sources and Incoming/Outgoing Colours -/

/-- For every colourability sink `w` (including `w = []`), prepending either bit preserves `xi`:
`xi (false :: w) = xi w` and `xi (true :: w) = xi w`. -/
theorem xi_cons_of_isColourableSink {w : List Bool} (hs : IsColourableSink w) :
    xi (false :: w) = xi w ∧ xi (true :: w) = xi w := by
  by_cases hw : w = []
  · subst hw
    simp [xi_singleton]
  · obtain ⟨hc0, hc1⟩ := isColourableWord_cons_of_isColourableSink hw hs
    have hcw : xi w ≠ 0 :=
      isColourableWord_iff_xi_ne_zero.1 (isColourableWord_of_isColourableSink hw hs)
    rw [isColourableWord_iff_xi_ne_zero] at hc0 hc1
    exact ⟨xi_eq_xi_rightSuffix (List.cons_ne_nil _ _) hc0 (by simpa using hcw),
      xi_eq_xi_rightSuffix (List.cons_ne_nil _ _) hc1 (by simpa using hcw)⟩

/-- For every non-trivial colourability sink `w` (`w ≠ []`), prepending either bit preserves `phi`:
`phi (false :: w) = phi w` and `phi (true :: w) = phi w`. -/
theorem phi_cons_of_isColourableSink {w : List Bool} (hw : w ≠ []) (hs : IsColourableSink w) :
    phi (false :: w) = phi w ∧ phi (true :: w) = phi w := by
  have hphi_ne_of_col : ∀ {u : List Bool}, IsColourableWord u → phi u ≠ 0 := fun hu hp ↦
    isColourableWord_iff_xi_ne_zero.1 hu (phi_eq_zero_iff_even_and_xi_eq_zero.1 hp).2
  obtain ⟨hc0, hc1⟩ := isColourableWord_cons_of_isColourableSink hw hs
  have hpw := hphi_ne_of_col (isColourableWord_of_isColourableSink hw hs)
  exact ⟨phi_cons_eq_of_ne_zero false (hphi_ne_of_col hc0) hpw,
    phi_cons_eq_of_ne_zero true (hphi_ne_of_col hc1) hpw⟩

/-- For every colourability sink `w` (including `w = []`), prepending either bit multiplies `psi`
by `xi w`: `psi (false :: w) = xi w * psi w` and `psi (true :: w) = xi w * psi w`. -/
theorem psi_cons_of_isColourableSink {w : List Bool} (hs : IsColourableSink w) :
    psi (false :: w) = xi w * psi w ∧ psi (true :: w) = xi w * psi w := by
  by_cases hw : w = []
  · subst hw
    simp
  · obtain ⟨hx0, hx1⟩ := xi_cons_of_isColourableSink hs
    obtain ⟨hp0, hp1⟩ := phi_cons_of_isColourableSink hw hs
    refine ⟨?_, ?_⟩
    · rw [psi_def, psi_def, List.length_cons, hx0, hp0, pow_succ']
      ring
    · rw [psi_def, psi_def, List.length_cons, hx1, hp1, pow_succ']
      ring

/-- For every colourability source `w` (including `w = []`), appending either bit preserves `xi`:
`xi (w ++ [false]) = xi w` and `xi (w ++ [true]) = xi w`. -/
theorem xi_concat_of_isColourableSource {w : List Bool} (hs : IsColourableSource w) :
    xi (w ++ [false]) = xi w ∧ xi (w ++ [true]) = xi w := by
  obtain ⟨hr0, hr1⟩ := xi_cons_of_isColourableSink (isColourableSink_wordRev_iff.2 hs)
  rw [← wordRev_concat, xi_wordRev, xi_wordRev, neg_inj] at hr0 hr1
  exact ⟨hr0, hr1⟩

/-- For every non-trivial colourability source `w` (`w ≠ []`), appending either bit negates `phi`:
`phi (w ++ [false]) = -phi w` and `phi (w ++ [true]) = -phi w`. -/
theorem phi_concat_of_isColourableSource {w : List Bool} (hw : w ≠ [])
    (hs : IsColourableSource w) :
    phi (w ++ [false]) = -phi w ∧ phi (w ++ [true]) = -phi w := by
  have hphi_ne_of_col : ∀ {u : List Bool}, IsColourableWord u → phi u ≠ 0 := fun hu hp ↦
    isColourableWord_iff_xi_ne_zero.1 hu (phi_eq_zero_iff_even_and_xi_eq_zero.1 hp).2
  obtain ⟨hc0, hc1⟩ := isColourableWord_concat_of_isColourableSource hw hs
  have hpw := hphi_ne_of_col (isColourableWord_of_isColourableSource hw hs)
  exact ⟨phi_concat_eq_neg_of_ne_zero false (hphi_ne_of_col hc0) hpw,
    phi_concat_eq_neg_of_ne_zero true (hphi_ne_of_col hc1) hpw⟩

/-- For every colourability source `w` (including `w = []`), appending either bit multiplies `psi`
by `-xi w`: `psi (w ++ [false]) = -xi w * psi w` and `psi (w ++ [true]) = -xi w * psi w`. -/
theorem psi_concat_of_isColourableSource {w : List Bool} (hs : IsColourableSource w) :
    psi (w ++ [false]) = -xi w * psi w ∧ psi (w ++ [true]) = -xi w * psi w := by
  obtain ⟨hr0, hr1⟩ := psi_cons_of_isColourableSink (isColourableSink_wordRev_iff.2 hs)
  rw [← wordRev_concat, psi_wordRev, xi_wordRev, psi_wordRev] at hr0 hr1
  exact ⟨by linarith, by linarith⟩

/-- Boundary counterexample at `w = []` for `phi` on sinks and sources: `[]` is both a
colourability sink and a colourability source with `phi [] = 0`, whereas `phi [false] = -1` and
`phi [true] = 1`. -/
theorem empty_sink_source_phi_counterexample :
    IsColourableSink [] ∧ phi (false :: []) = -1 ∧ phi (true :: []) = 1 ∧ phi [] = 0 ∧
      ¬ (phi (false :: []) = phi [] ∧ phi (true :: []) = phi []) ∧
      IsColourableSource [] ∧ phi ([] ++ [false]) = -1 ∧ phi ([] ++ [true]) = 1 ∧
      ¬ (phi ([] ++ [false]) = -phi [] ∧ phi ([] ++ [true]) = -phi []) := by
  simp

/-- Whenever both right extensions `w ++ [false]` and `w ++ [true]` of `w` are colourable, they
receive the same `psi` colour. -/
theorem psi_concat_false_eq_psi_concat_true {w : List Bool}
    (h0 : IsColourableWord (w ++ [false])) (h1 : IsColourableWord (w ++ [true])) :
    psi (w ++ [false]) = psi (w ++ [true]) := by
  by_cases hs : IsColourableSource w
  · obtain ⟨hp0, hp1⟩ := psi_concat_of_isColourableSource hs
    exact hp0.trans hp1.symm
  · have hex : ∃ a : Bool, IsColourableWord (a :: w) := by
      rw [isColourableSource_iff] at hs
      push Not at hs
      by_cases hf : IsColourableWord (false :: w)
      · exact ⟨false, hf⟩
      · exact ⟨true, hs hf⟩
    obtain ⟨a, ha⟩ := hex
    have hne_b : ∀ {b : Bool}, IsColourableWord (w ++ [b]) → psi (a :: w) ≠ psi (w ++ [b]) :=
      fun {b} hb ↦ by
        have hw_ne : w ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)
        have hl : leftPrefix (a :: (w ++ [b])) = a :: w := by
          rw [leftPrefix_cons_of_ne_nil a hw_ne, leftPrefix_concat]
        have hr : rightSuffix (a :: (w ++ [b])) = w ++ [b] := rightSuffix_cons a (w ++ [b])
        have hne := psi_leftPrefix_ne_psi_rightSuffix (List.cons_ne_nil a (w ++ [b]))
          (hl.symm ▸ ha) (hr.symm ▸ hb)
        rwa [hl, hr] at hne
    have hne0 := hne_b h0
    have hne1 := hne_b h1
    rcases psi_eq_neg_one_or_one_of_ne_zero (isColourableWord_iff.1 ha) with ha_v | ha_v <;>
      rcases psi_eq_neg_one_or_one_of_ne_zero (isColourableWord_iff.1 h0) with h0_v | h0_v <;>
      rcases psi_eq_neg_one_or_one_of_ne_zero (isColourableWord_iff.1 h1) with h1_v | h1_v <;>
      omega

/-- Whenever both left extensions `false :: w` and `true :: w` of `w` are colourable, they
receive the same `psi` colour. -/
theorem psi_false_cons_eq_psi_true_cons {w : List Bool}
    (h0 : IsColourableWord (false :: w)) (h1 : IsColourableWord (true :: w)) :
    psi (false :: w) = psi (true :: w) := by
  have hr0 : IsColourableWord (wordRev w ++ [false]) := by
    rw [← wordRev_cons, isColourableWord_wordRev_iff]; exact h0
  have hr1 : IsColourableWord (wordRev w ++ [true]) := by
    rw [← wordRev_cons, isColourableWord_wordRev_iff]; exact h1
  have heq := psi_concat_false_eq_psi_concat_true hr0 hr1
  rw [← wordRev_cons, ← wordRev_cons, psi_wordRev, psi_wordRev, neg_inj] at heq
  exact heq

/-- For an odd-length binary string `w`, any colourable incoming extension `a :: w` has colour
`psi (a :: w) = phi w`. -/
theorem psi_cons_eq_phi_of_odd {w : List Bool} (hw : Odd w.length) {a : Bool}
    (ha : IsColourableWord (a :: w)) :
    psi (a :: w) = phi w := by
  have hev : Even (a :: w).length := by rw [List.length_cons]; exact hw.add_one
  have hp_aw : phi (a :: w) ≠ 0 := fun hp ↦
    isColourableWord_iff_xi_ne_zero.1 ha (phi_eq_zero_iff_even_and_xi_eq_zero.1 hp).2
  rw [psi_eq_phi_of_even hev]
  exact phi_cons_eq_of_ne_zero a hp_aw (phi_ne_zero_of_odd hw)

/-- For an odd-length binary string `w`, any colourable outgoing extension `w ++ [b]` has colour
`psi (w ++ [b]) = -phi w`. -/
theorem psi_concat_eq_neg_phi_of_odd {w : List Bool} (hw : Odd w.length) {b : Bool}
    (hb : IsColourableWord (w ++ [b])) :
    psi (w ++ [b]) = -phi w := by
  have hev : Even (w ++ [b]).length := by
    rw [List.length_append, List.length_singleton]; exact hw.add_one
  have hp_wb : phi (w ++ [b]) ≠ 0 := fun hp ↦
    isColourableWord_iff_xi_ne_zero.1 hb (phi_eq_zero_iff_even_and_xi_eq_zero.1 hp).2
  rw [psi_eq_phi_of_even hev]
  exact phi_concat_eq_neg_of_ne_zero b hp_wb (phi_ne_zero_of_odd hw)

/-! ### 5. Absence of Small Non-Trivial Sinks and Exact Formula $S_n = K_n - 4$ -/

/-- No nonempty binary string of length at most `4` is a colourability sink. -/
theorem not_isColourableSink_of_ne_nil_of_length_le_four {w : List Bool} (hw : w ≠ [])
    (hlen : w.length ≤ 4) : ¬ IsColourableSink w := by
  rcases w with _ | ⟨a, u⟩
  · exact (hw rfl).elim
  · rintro hs
    obtain ⟨h0, h1⟩ := isColourableSink_iff.1 hs
    have hlen0 : ((a :: u) ++ [false]).length ≤ 5 := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢; omega
    have hlen1 : ((a :: u) ++ [true]).length ≤ 5 := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢; omega
    have hp0 : ((a :: u) ++ [false]).Palindrome := by
      by_contra hnp
      exact h0 ((isColourableWord_iff_not_palindrome_of_length_le_five hlen0).2 hnp)
    have hp1 : ((a :: u) ++ [true]).Palindrome := by
      by_contra hnp
      exact h1 ((isColourableWord_iff_not_palindrome_of_length_le_five hlen1).2 hnp)
    have hr0 := palindrome_iff_wordRev_eq.1 hp0
    have hr1 := palindrome_iff_wordRev_eq.1 hp1
    rw [wordRev_concat, List.cons_append] at hr0 hr1
    have ha0 : false = a := (List.cons.inj hr0).1
    have ha1 : true = a := (List.cons.inj hr1).1
    exact Bool.false_ne_true (ha0.trans ha1.symm)

/-- No nonempty binary string of length at most `4` is a colourability source. -/
theorem not_isColourableSource_of_ne_nil_of_length_le_four {w : List Bool} (hw : w ≠ [])
    (hlen : w.length ≤ 4) : ¬ IsColourableSource w := by
  rw [← isColourableSink_wordRev_iff]
  exact not_isColourableSink_of_ne_nil_of_length_le_four (wordRev_eq_nil_iff.not.2 hw)
    (by rw [length_wordRev]; exact hlen)

/-- The unique binary string `[]` of length `0` is a colourability sink (`sinkCount 0 = 1`). -/
@[simp, grind =] theorem sinkCount_zero : sinkCount 0 = 1 := by
  rw [sinkCount_def, wordsOfLength_zero, Finset.filter_singleton,
    ite_eq_left isColourableSink_nil, Finset.card_singleton]

private theorem sinkCount_eq_zero_of_pos_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    sinkCount n = 0 := by
  rw [sinkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw
  rw [mem_wordsOfLength] at hw
  exact not_isColourableSink_of_ne_nil_of_length_le_four
    (List.ne_nil_of_length_pos (by omega)) (by omega)

/-- There are no colourability sinks of length `1`. -/
theorem sinkCount_one : sinkCount 1 = 0 := sinkCount_eq_zero_of_pos_le_four le_rfl (by omega)

/-- There are no colourability sinks of length `2`. -/
theorem sinkCount_two : sinkCount 2 = 0 := sinkCount_eq_zero_of_pos_le_four (by omega) (by omega)

/-- There are no colourability sinks of length `3`. -/
theorem sinkCount_three : sinkCount 3 = 0 := sinkCount_eq_zero_of_pos_le_four (by omega) (by omega)

/-- There are no colourability sinks of length `4`. -/
theorem sinkCount_four : sinkCount 4 = 0 := sinkCount_eq_zero_of_pos_le_four (by omega) le_rfl

private theorem xi_rightSuffix_eq_zero_of_isColourableSink {w : List Bool}
    (hs : IsColourableSink w) : xi (rightSuffix w) = 0 := by
  by_cases hw : w = []
  · subst hw; simp
  · have hxi0 : xi (w ++ [false]) = 0 := (isColourableSink_iff_xi_eq_zero.1 hs).1
    have hlen : 2 ≤ (w ++ [false]).length := by
      have := List.length_pos_iff.2 hw
      simp only [List.length_append, List.length_singleton]; omega
    simpa only [middleInfix_concat] using xi_middleInfix_eq_zero hlen hxi0

private theorem first_false_last_true_of_middleInfix_zero_xi_one {u : List Bool}
    (hu4 : 4 ≤ u.length) (hm : xi (middleInfix u) = 0) (hx1 : xi u = 1) :
    u[0]? = some false ∧ u[u.length - 1]? = some true := by
  set m := u.length
  have hnot : ¬ IsPosEvenAltZero u ∧ ¬ IsPosEvenAltOne u := by
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
      have hev2 : Even (m - 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      have hm_eq : middleInfix u = altOne (m - 2) := by
        conv_lhs => rw [heq]
        exact middleInfix_altZero m
      rw [hm_eq, xi_altOne_of_even_pos hev2 (by omega)] at hm
      omega
    · obtain ⟨_, hev, heq⟩ := isPosEvenAltOne_iff.1 h1
      have hev2 : Even (m - 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      have hm_eq : middleInfix u = altZero (m - 2) := by
        conv_lhs => rw [heq]
        exact middleInfix_altOne m
      rw [hm_eq, xi_altZero_of_even_pos hev2 (by omega)] at hm
      omega
  have hsign := xi_eq_sign_of_not_posEvenAlt (List.ne_nil_of_length_pos (by omega)) hnot.1 hnot.2
  rw [hx1] at hsign
  have hpos : 0 < xi (leftPrefix u) + xi (rightSuffix u) := Int.sign_eq_one_iff_pos.1 hsign.symm
  have hcases :
      (xi (leftPrefix u) = 0 ∧ xi (rightSuffix u) = 1) ∨
        (xi (leftPrefix u) = 1 ∧ xi (rightSuffix u) = 0) ∨
        (xi (leftPrefix u) = 1 ∧ xi (rightSuffix u) = 1) := by
    rcases xi_mem_three_values (leftPrefix u) with hl | hl | hl <;>
      rcases xi_mem_three_values (rightSuffix u) with hr | hr | hr <;> omega
  rcases hcases with h01 | h10 | h11
  · have hu_eq : u = allZero (m - 1) ++ [true] :=
      (xi_left_eq_zero_and_xi_right_eq_one_iff (by omega) rfl hm).1 h01
    change u[0]? = some false ∧ u[m - 1]? = some true
    rw [hu_eq]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by simp),
        List.getElem_append_left (by simp; omega), getElem_allZero]
    · rw [List.getElem?_eq_getElem (by simp),
        List.getElem_append_right (by simp)]
      simp
  · have hu_eq : u = false :: allOne (m - 1) :=
      (xi_left_eq_one_and_xi_right_eq_zero_iff (by omega) rfl hm).1 h10
    change u[0]? = some false ∧ u[m - 1]? = some true
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    rw [hu_eq]
    refine ⟨rfl, ?_⟩
    rw [hm1, List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp), getElem_allOne]
  · obtain ⟨hu_eq | hu_eq, hodd⟩ :=
      (xi_left_eq_one_and_xi_right_eq_one_iff hu4 rfl hm).1 h11
    · have hodd2 : Odd (m - 2) := by rcases hodd with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      change u[0]? = some false ∧ u[m - 1]? = some true
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hu_eq]
      refine ⟨rfl, ?_⟩
      rw [hm1, List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp),
        getElem_altZero, Option.some.injEq, decide_eq_true_eq]
      exact hodd2
    · change u[0]? = some false ∧ u[m - 1]? = some true
      rw [hu_eq]
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by simp),
          List.getElem_append_left (by simp; omega), getElem_altZero]
        simp
      · rw [List.getElem?_eq_getElem (by simp),
          List.getElem_append_right (by simp)]
        simp

private theorem last_eq_not_first_of_middleInfix_zero_xi_ne_zero {u : List Bool}
    (hu4 : 4 ≤ u.length) (hm : xi (middleInfix u) = 0) (hne : xi u ≠ 0) :
    u[u.length - 1]'(by omega) = !(u[0]'(by omega)) := by
  rcases xi_mem_three_values u with hx | hx | hx
  · have hc_len : 4 ≤ (wordComp u).length := by rw [length_wordComp]; exact hu4
    have hc_m : xi (middleInfix (wordComp u)) = 0 := by
      rw [middleInfix_wordComp, xi_wordComp, hm, neg_zero]
    have hc_1 : xi (wordComp u) = 1 := by rw [xi_wordComp, hx]; rfl
    obtain ⟨hc0, hcl⟩ := first_false_last_true_of_middleInfix_zero_xi_one hc_len hc_m hc_1
    rw [List.getElem?_eq_getElem (by rw [length_wordComp]; omega), getElem_wordComp,
      Option.some.injEq] at hc0
    rw [length_wordComp, List.getElem?_eq_getElem (by rw [length_wordComp]; omega),
      getElem_wordComp, Option.some.injEq] at hcl
    have hu0 : u[0]'(by omega) = true := by revert hc0; cases u[0]'(by omega) <;> simp
    have hul : u[u.length - 1]'(by omega) = false := by
      revert hcl; cases u[u.length - 1]'(by omega) <;> simp
    rw [hu0, hul]; rfl
  · exact (hne hx).elim
  · obtain ⟨hu0, hul⟩ := first_false_last_true_of_middleInfix_zero_xi_one hu4 hm hx
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hu0
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hul
    rw [hu0, hul]; rfl

private theorem card_rightSuffix_zero_not_sink_eq_card_middleInfix {n : ℕ} (hn : 3 ≤ n) :
    ((wordsOfLength n).filter fun w ↦ xi (rightSuffix w) = 0 ∧ ¬ IsColourableSink w).card =
      ((wordsOfLength (n + 1)).filter fun u ↦ xi (middleInfix u) = 0 ∧ xi u ≠ 0).card := by
  symm
  refine Finset.card_bij (fun u _ ↦ leftPrefix u) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hu ⊢
    obtain ⟨hlen, hm, hne⟩ := hu
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨by rw [length_leftPrefix, hlen]; omega, by rwa [rightSuffix_leftPrefix], fun hs ↦ ?_⟩
    obtain ⟨hs0, hs1⟩ := isColourableSink_iff_xi_eq_zero.1 hs
    have hu_dec := (eq_leftPrefix_append_getLast hu_ne).symm
    cases hb : u.getLast hu_ne
    · rw [hb] at hu_dec; exact hne (hu_dec ▸ hs0)
    · rw [hb] at hu_dec; exact hne (hu_dec ▸ hs1)
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hu₁ hu₂
    obtain ⟨hlen1, hm1, hne1⟩ := hu₁
    obtain ⟨hlen2, hm2, hne2⟩ := hu₂
    have hu1_ne : u₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hu2_ne : u₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0_eq : u₁[0]'(by omega) = u₂[0]'(by omega) := by
      have hget := congrArg (·[0]?) heq
      have hl1 : 0 < (leftPrefix u₁).length := by rw [length_leftPrefix, hlen1]; omega
      have hl2 : 0 < (leftPrefix u₂).length := by rw [length_leftPrefix, hlen2]; omega
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
        getElem_leftPrefix, getElem_leftPrefix] at hget
      exact Option.some.inj hget
    have hl1_bit := last_eq_not_first_of_middleInfix_zero_xi_ne_zero (by omega) hm1 hne1
    have hl2_bit := last_eq_not_first_of_middleInfix_zero_xi_ne_zero (by omega) hm2 hne2
    have hlast_eq : u₁.getLast hu1_ne = u₂.getLast hu2_ne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hl1_bit, hl2_bit, h0_eq]
    calc
      u₁ = leftPrefix u₁ ++ [u₁.getLast hu1_ne] := (eq_leftPrefix_append_getLast hu1_ne).symm
      _ = leftPrefix u₂ ++ [u₂.getLast hu2_ne] := by rw [heq, hlast_eq]
      _ = u₂ := eq_leftPrefix_append_getLast hu2_ne
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hw ⊢
    obtain ⟨hlen, hr0, hns⟩ := hw
    rw [isColourableSink_iff_xi_eq_zero] at hns
    push Not at hns
    by_cases h0 : xi (w ++ [false]) = 0
    · refine ⟨w ++ [true], ⟨?_, ?_, hns h0⟩, leftPrefix_concat w true⟩
      · simp [hlen]
      · rwa [middleInfix_concat]
    · refine ⟨w ++ [false], ⟨?_, ?_, h0⟩, leftPrefix_concat w false⟩
      · simp [hlen]
      · rwa [middleInfix_concat]

/-- Exact enumeration of colourability sinks: for every `n ≥ 3`,
`sinkCount n = nonColourableCount n - 4`. -/
theorem sinkCount_eq_nonColourableCount_sub_four {n : ℕ} (hn : 3 ≤ n) :
    sinkCount n = nonColourableCount n - 4 := by
  let S := (wordsOfLength n).filter IsColourableSink
  let N := (wordsOfLength n).filter fun w ↦ xi (rightSuffix w) = 0 ∧ ¬ IsColourableSink w
  let R := (wordsOfLength n).filter fun w ↦ xi (rightSuffix w) = 0
  have hdisj : Disjoint S N :=
    Finset.disjoint_filter.2 fun _ _ hs ⟨_, hns⟩ ↦ hns hs
  have hunion : S ∪ N = R := by
    ext w
    simp only [S, N, R, Finset.mem_union, Finset.mem_filter, mem_wordsOfLength]
    refine ⟨?_, fun ⟨hlen, hr0⟩ ↦ ?_⟩
    · rintro (⟨hlen, hs⟩ | ⟨hlen, hr0, _⟩)
      · exact ⟨hlen, xi_rightSuffix_eq_zero_of_isColourableSink hs⟩
      · exact ⟨hlen, hr0⟩
    · by_cases hs : IsColourableSink w
      · exact .inl ⟨hlen, hs⟩
      · exact .inr ⟨hlen, hr0, hs⟩
  have hR_card : R.card = 2 * nonColourableCount (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    dsimp only [R]
    conv_lhs => rw [hn_eq]
    rw [card_filter_rightSuffix_wordsOfLength (n - 1) (fun u ↦ xi u = 0),
      ← nonColourableCount_eq_card_xi_eq_zero]
  have hsum : sinkCount n + N.card = 2 * nonColourableCount (n - 1) := by
    rw [sinkCount_def]
    change S.card + N.card = _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hR_card]
  rw [card_rightSuffix_zero_not_sink_eq_card_middleInfix hn] at hsum
  rcases Nat.even_or_odd n with hev | hodd
  · have hodd_succ : Odd (n + 1) := hev.add_one
    rw [card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_odd (by omega) hodd_succ] at hsum
    have hn4 : 4 ≤ n := by rcases hev with ⟨q, hq⟩; omega
    have hodd_pred : Odd (n - 1) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have h6_pred := six_mul_nonColourableCount_of_odd (by omega) hodd_pred
    have h6_n := six_mul_nonColourableCount_of_even (by omega) hev
    have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.pow_succ]
      ring
    omega
  · have hev_succ : Even (n + 1) := hodd.add_one
    rw [card_middleInfix_xi_eq_zero_and_xi_ne_zero_of_even (by omega) hev_succ] at hsum
    have hev_pred : Even (n - 1) := by rcases hodd with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hdouble : nonColourableCount n = 2 * nonColourableCount (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hn_eq]
      exact nonColourableCount_succ_of_even hev_pred
    omega

/-- Integer-cast identity `(sinkCount n : ℤ) = (nonColourableCount n : ℤ) - 4` for all `n ≥ 3`. -/
theorem sinkCount_cast_int {n : ℕ} (hn : 3 ≤ n) :
    (sinkCount n : ℤ) = (nonColourableCount n : ℤ) - 4 := by
  rw [sinkCount_eq_nonColourableCount_sub_four hn, Nat.cast_sub (four_le_nonColourableCount hn)]
  rfl

/-- Exact enumeration of colourability sources: for every `n ≥ 3`,
`sourceCount n = nonColourableCount n - 4`. -/
theorem sourceCount_eq_nonColourableCount_sub_four {n : ℕ} (hn : 3 ≤ n) :
    sourceCount n = nonColourableCount n - 4 := by
  rw [← sinkCount_eq_sourceCount, sinkCount_eq_nonColourableCount_sub_four hn]

/-- Integer-cast identity `(sourceCount n : ℤ) = (nonColourableCount n : ℤ) - 4` for all `n ≥ 3`. -/
theorem sourceCount_cast_int {n : ℕ} (hn : 3 ≤ n) :
    (sourceCount n : ℤ) = (nonColourableCount n : ℤ) - 4 := by
  rw [← sinkCount_eq_sourceCount, sinkCount_cast_int hn]

/-- Values of `sinkCount n` for `0 ≤ n ≤ 11`. -/
theorem table_sinkCount :
    sinkCount 0 = 1 ∧ sinkCount 1 = 0 ∧ sinkCount 2 = 0 ∧ sinkCount 3 = 0 ∧
      sinkCount 4 = 0 ∧ sinkCount 5 = 4 ∧ sinkCount 6 = 8 ∧ sinkCount 7 = 20 ∧
      sinkCount 8 = 40 ∧ sinkCount 9 = 84 ∧ sinkCount 10 = 168 ∧ sinkCount 11 = 340 := by
  obtain ⟨_, _, _, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11⟩ := table_nonColourableCount
  refine ⟨sinkCount_zero, sinkCount_one, sinkCount_two, ?_⟩
  simp only [sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 3),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 4),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 5),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 6),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 7),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 8),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 9),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 10),
    sinkCount_eq_nonColourableCount_sub_four (by omega : 3 ≤ 11),
    hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11]
  decide

/-! ### 6. Canonical De Bruijn Subdigraph of Colourable Edges -/

/-- The spanning subdigraph of the `n`-dimensional binary de Bruijn digraph `deBruijnDigraph Bool n`
obtained by retaining only colourable directed edges `a :: x → x ++ [b]` with
`IsColourableWord (a :: (x ++ [b]))`. -/
def colourableDeBruijnDigraph (n : ℕ) : Digraph (DeBruijnVertex Bool n) where
  Adj u v := ∃ (x : List Bool) (a b : Bool),
    u.val = a :: x ∧ v.val = x ++ [b] ∧ IsColourableWord (a :: (x ++ [b]))

/-- Definitional characterization of adjacency in `colourableDeBruijnDigraph n`. -/
@[simp, grind =]
theorem colourableDeBruijnDigraph_adj {n : ℕ} (u v : DeBruijnVertex Bool n) :
    (colourableDeBruijnDigraph n).Adj u v ↔
      ∃ (x : List Bool) (a b : Bool),
        u.val = a :: x ∧ v.val = x ++ [b] ∧ IsColourableWord (a :: (x ++ [b])) :=
  Iff.rfl

/-- `colourableDeBruijnDigraph n` is a spanning subdigraph of `deBruijnDigraph Bool n`: every
directed edge of `colourableDeBruijnDigraph n` is a directed edge of `deBruijnDigraph Bool n`. -/
theorem colourableDeBruijnDigraph_le_deBruijnDigraph (n : ℕ) :
    colourableDeBruijnDigraph n ≤ deBruijnDigraph Bool n :=
  fun _ _ ⟨x, a, b, hu, hv, _⟩ ↦ ⟨x, a, b, hu, hv⟩

/-- Shift-and-colourability characterization of adjacency in `colourableDeBruijnDigraph n` for
`n ≥ 1`. -/
theorem colourableDeBruijnDigraph_adj_iff_of_pos {n : ℕ} (hn : 1 ≤ n)
    {u v : DeBruijnVertex Bool n} :
    (colourableDeBruijnDigraph n).Adj u v ↔
      u.val.drop 1 = v.val.take (n - 1) ∧
        IsColourableWord
          (u.val ++ [v.val.getLast (List.ne_nil_of_length_pos (by rw [v.length_val]; omega))]) := by
  have hv_ne : v.val ≠ [] := List.ne_nil_of_length_pos (by rw [v.length_val]; omega)
  constructor
  · rintro ⟨x, a, b, hu, hv, hcol⟩
    have hadj : DeBruijnAdj u v := ⟨x, a, b, hu, hv⟩
    refine ⟨(deBruijnAdj_iff_drop_eq_take hn).1 hadj, ?_⟩
    have hlast : v.val.getLast hv_ne = b := by simp [hv]
    rw [hlast, hu, List.cons_append]
    exact hcol
  · rintro ⟨hdrop, hcol⟩
    obtain ⟨x, a, b, hu, hv⟩ := (deBruijnAdj_iff_drop_eq_take hn).2 hdrop
    have hlast : v.val.getLast hv_ne = b := by simp [hv]
    rw [hlast, hu, List.cons_append] at hcol
    exact ⟨x, a, b, hu, hv, hcol⟩

/-- Decidable adjacency relation on `colourableDeBruijnDigraph n`. -/
instance instDecidableRelColourableDeBruijnAdj {n : ℕ} :
    DecidableRel (colourableDeBruijnDigraph n).Adj :=
  fun u v ↦ match n, u, v with
  | 0, u, _ => isFalse (by
      rintro ⟨x, a, _, hu, _, _⟩
      have h := u.length_val
      rw [hu, List.length_cons] at h
      omega)
  | n' + 1, _, _ =>
    decidable_of_iff _ (colourableDeBruijnDigraph_adj_iff_of_pos (Nat.succ_pos n')).symm

/-- For `n ≥ 1`, a vertex `u` in `colourableDeBruijnDigraph n` has out-degree `0` (no outgoing
colourable edges) if and only if `u.val` is a colourability sink. -/
theorem forall_not_colourableDeBruijnDigraph_adj_right_iff {n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex Bool n) :
    (∀ v, ¬ (colourableDeBruijnDigraph n).Adj u v) ↔ IsColourableSink u.val := by
  have hu_pos : 0 < u.val.length := by rw [u.length_val]; omega
  rcases hu_eq : u.val with _ | ⟨a, x⟩
  · rw [hu_eq, List.length_nil] at hu_pos; omega
  · have hx_len : x.length = n - 1 := by
      have h := u.length_val
      rw [hu_eq, List.length_cons] at h
      omega
    rw [isColourableSink_iff]
    constructor
    · intro hno
      have hnot_col : ∀ b : Bool, ¬ IsColourableWord ((a :: x) ++ [b]) := fun b hcol ↦ by
        let vb : DeBruijnVertex Bool n :=
          DeBruijnVertex.mk (x ++ [b]) (by simp [hx_len]; omega)
        exact hno vb ⟨x, a, b, hu_eq, DeBruijnVertex.val_mk _ _, by simpa using hcol⟩
      exact ⟨hnot_col false, hnot_col true⟩
    · rintro ⟨h0, h1⟩ v ⟨x', a', b, hu', hv', hcol⟩
      have heq_w : a' :: (x' ++ [b]) = (a :: x) ++ [b] := by
        rw [← List.cons_append, ← hu', hu_eq]
      rw [heq_w] at hcol
      cases b
      · exact h0 hcol
      · exact h1 hcol

/-- For `n ≥ 1`, a vertex `u` in `colourableDeBruijnDigraph n` has in-degree `0` (no incoming
colourable edges) if and only if `u.val` is a colourability source. -/
theorem forall_not_colourableDeBruijnDigraph_adj_left_iff {n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex Bool n) :
    (∀ v, ¬ (colourableDeBruijnDigraph n).Adj v u) ↔ IsColourableSource u.val := by
  have hu_ne : u.val ≠ [] := List.ne_nil_of_length_pos (by rw [u.length_val]; omega)
  set x := leftPrefix u.val
  set b := u.val.getLast hu_ne
  have hu_eq : u.val = x ++ [b] := (eq_leftPrefix_append_getLast hu_ne).symm
  have hx_len : x.length = n - 1 := by
    rw [length_leftPrefix, u.length_val]
  rw [isColourableSource_iff]
  constructor
  · intro hno
    have hnot_col : ∀ a : Bool, ¬ IsColourableWord (a :: u.val) := fun a hcol ↦ by
      let va : DeBruijnVertex Bool n :=
        DeBruijnVertex.mk (a :: x) (by simp [hx_len]; omega)
      exact hno va ⟨x, a, b, DeBruijnVertex.val_mk _ _, hu_eq, hu_eq ▸ hcol⟩
    exact ⟨hnot_col false, hnot_col true⟩
  · rintro ⟨h0, h1⟩ v ⟨x', a, b', _, hu', hcol⟩
    rw [← hu'] at hcol
    cases a
    · exact h0 hcol
    · exact h1 hcol

/-- Removing all non-colourable edges from the `n`-dimensional binary de Bruijn graph (`n ≥ 1`)
leaves no isolated vertices: every vertex has either an outgoing or an incoming colourable edge. -/
theorem exists_colourableDeBruijnDigraph_adj_of_pos {n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex Bool n) :
    (∃ v, (colourableDeBruijnDigraph n).Adj u v) ∨
      (∃ v, (colourableDeBruijnDigraph n).Adj v u) := by
  by_contra h
  push Not at h
  obtain ⟨hout, hin⟩ := h
  have hsink : IsColourableSink u.val :=
    (forall_not_colourableDeBruijnDigraph_adj_right_iff hn u).1 hout
  have hsrc : IsColourableSource u.val :=
    (forall_not_colourableDeBruijnDigraph_adj_left_iff hn u).1 hin
  have hnil : u.val = [] := isColourableSink_and_isColourableSource_iff.1 ⟨hsink, hsrc⟩
  have hlen := u.length_val
  rw [hnil, List.length_nil] at hlen
  omega

private def deBruijnSubtypeEquivFilter (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    {u : DeBruijnVertex Bool n // P u.val} ≃ {w : List Bool // w ∈ (wordsOfLength n).filter P} where
  toFun u := ⟨u.1.val, Finset.mem_filter.2 ⟨mem_wordsOfLength.2 u.1.length_val, u.2⟩⟩
  invFun w :=
    ⟨DeBruijnVertex.mk w.1 (mem_wordsOfLength.1 (Finset.mem_filter.1 w.2).1),
      (Finset.mem_filter.1 w.2).2⟩
  left_inv _ := Subtype.ext (DeBruijnVertex.ext rfl)
  right_inv _ := rfl

private theorem card_deBruijnSubtype_eq_card_filter (n : ℕ) (P : List Bool → Prop)
    [DecidablePred P] :
    Fintype.card {u : DeBruijnVertex Bool n // P u.val} =
      ((wordsOfLength n).filter P).card := by
  rw [Fintype.card_congr (deBruijnSubtypeEquivFilter n P), Fintype.card_coe]

/-- For every dimension `n ≥ 3`, the number of sinks (vertices of out-degree `0`) in
`colourableDeBruijnDigraph n` equals `nonColourableCount n - 4`. -/
theorem card_colourableDeBruijn_sinks {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card {u : DeBruijnVertex Bool n // ∀ v, ¬ (colourableDeBruijnDigraph n).Adj u v} =
      nonColourableCount n - 4 := by
  have hequiv := Equiv.subtypeEquivRight fun u : DeBruijnVertex Bool n ↦
    forall_not_colourableDeBruijnDigraph_adj_right_iff (by omega) u
  rw [Fintype.card_congr hequiv, card_deBruijnSubtype_eq_card_filter n IsColourableSink,
    ← sinkCount_def, sinkCount_eq_nonColourableCount_sub_four hn]

/-- For every dimension `n ≥ 3`, the number of sources (vertices of in-degree `0`) in
`colourableDeBruijnDigraph n` equals `nonColourableCount n - 4`. -/
theorem card_colourableDeBruijn_sources {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card {u : DeBruijnVertex Bool n // ∀ v, ¬ (colourableDeBruijnDigraph n).Adj v u} =
      nonColourableCount n - 4 := by
  have hequiv := Equiv.subtypeEquivRight fun u : DeBruijnVertex Bool n ↦
    forall_not_colourableDeBruijnDigraph_adj_left_iff (by omega) u
  rw [Fintype.card_congr hequiv, card_deBruijnSubtype_eq_card_filter n IsColourableSource,
    ← sourceCount_def, sourceCount_eq_nonColourableCount_sub_four hn]

end Papers.arxiv_2411_00562
