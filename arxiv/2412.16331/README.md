# Efficient Points in a Sum of Sets of Alternatives (`arXiv:2412.16331`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anas Mifrani, *Efficient points in a sum of sets of alternatives*,
`arXiv:2412.16331` (`sn-article.tex`, submitted 2025-10-27), carried out under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`sn-article.tex`, strictly before `\end{document}` at line 1496;
submitted 2025-10-27), together with Lean counterexamples satisfying the paper's standing
assumptions and amended statements proved in the formalization.

1. **Section 2 (`sn-article.tex`, line 213) — Transfer of `(P4)`, `(P5)`, and `(P2)` to the strict relation $P$**
   - **Source statement**: *"Note that when any one of properties (P1), (P3), (P4) and (P5) holds of $R$, it also holds of $P$. Reflexivity does not hold of $P$, and nor does (P2)."*
   - **Note**:
     1. While `(P1)` and `(P3)` each transfer individually from $R$ to `Order.StrictPart R`, properties `(P4)` and `(P5)` do not transfer in general under reflexivity alone when `(P1)` and `(P3)` are absent.
     2. Contrary to *"and nor does (P2)"*, property `(P2)` (antisymmetry) always holds for `Order.StrictPart R` because $P$ is asymmetric (so $x P y$ and $y P x$ are jointly impossible), whereas reflexivity indeed fails on every nonempty carrier.
   - **Counterexamples**: [`exists_refl_isPropP4_isPropP5_not_strictPart`](Papers/arxiv_2412_16331/Defs.lean) constructs a reflexive relation $R$ on $(\mathbb{Z}, +)$ and $B = \{1\}$ satisfying both `IsPropP4 R B` and `IsPropP5 R B`, while both `IsPropP4 (Order.StrictPart R) B` and `IsPropP5 (Order.StrictPart R) B` fail (with `2 • 1 P 0` and `0 P (3 • 1)`). [`antisymm_strictPart`](Papers/arxiv_2412_16331/Defs.lean) establishes `(P2)` for `Order.StrictPart R` in general, and [`not_refl_and_antisymm_strictPart_ge`](Papers/arxiv_2412_16331/Defs.lean) witnesses both failure of reflexivity and validity of `(P2)` for `Order.StrictPart (· ≥ ·)` on $(\mathbb{Z}, +)$.
   - **Amended statements**: [`isPropP4_strictPart`](Papers/arxiv_2412_16331/Defs.lean) and [`isPropP5_strictPart`](Papers/arxiv_2412_16331/Defs.lean) establish the transfer under the additional hypotheses `(P1)` (transitivity) and `(P3)` (isotonicity), while [`antisymm_strictPart`](Papers/arxiv_2412_16331/Defs.lean) records `(P2)` for `Order.StrictPart R`.

2. **Section 3, Example 1 (`\label{ex1}`, `sn-article.tex`, lines 322–334) and Remark 6 (`\label{rem_thm6}`, line 872)**
   - **Source statement**: On $G = S_3$ with $A = \{(12), (13)\}$, $B = \{(123)\}$, and $\pi R \sigma$ defined by $|\mathrm{Fix}(\pi)| \ge |\mathrm{Fix}(\sigma)|$, Example 1 asserts that $R$ satisfies reflexivity, `(P1)`, and `(P3)` while failing `(P2)`, and that $A + B = A$ and $\mathscr{E}(A + B) = \mathscr{E}(A)$. Remark 6 later cites Example 1 alongside Example 2 as illustrating infinite $A$.
   - **Note**:
     1. $R$ violates isotonicity `(P3)`: for instance $\mathrm{id}\, R\, (12)$ holds ($3 \ge 1$), whereas $(12) + \mathrm{id} = (12)$ has $1$ fixed point and $(12) + (12) = \mathrm{id}$ has $3$.
     2. Under both permutation-composition orders, shifting $A = \{(12), (13)\}$ by $(123)$ introduces the third transposition $(23) \notin A$, so $A + B \neq A$, $B + A \neq A$, $\mathscr{E}(A + B) \neq \mathscr{E}(A)$, and $\mathscr{E}(B + A) \neq \mathscr{E}(A)$.
     3. $S_3$ has order $6$, so Example 1 is finite and does not furnish an infinite-$A$ counterexample in Remark 6.
   - **Counterexample and formalization**: [`ex1_source_erratum`](Papers/arxiv_2412_16331/Examples.lean) certifies the failures on `ex1A₀` and `ex1FixRel` for both composition orders; [`ex1_repaired`](Papers/arxiv_2412_16331/Examples.lean) restores all claimed conclusions on `Additive (Equiv.Perm (Fin 3))` using the full transposition set `ex1A` and the sign-equivalence relation `ex1SignRel`; [`rem_thm6`](Papers/arxiv_2412_16331/Counterexamples.lean) records `ex1A.Finite` alongside valid infinite-set examples `remCor1A` and `ex2A`.

3. **Section 3, Remark 3 (`\label{rem_cor1}`, `sn-article.tex`, lines 409–415)**
   - **Source statement**: On $G = (\mathscr{P}(\mathbb{N}), \triangle)$ with $X R Y \iff Y \subseteq X$, $A = \{\{n\}, \{0, 1, n\} : n \ge 2\}$, and $B = \{\{0, 1\}\}$, Remark 3 asserts that $A$ is stable, `(P2)`–`(P5)` hold, and $A + B = A$ despite $\{0, 1\} \neq \emptyset$.
   - **Note**: Although $A + B = A$ holds, $A$ is not stable (because $\{2\} \subset \{0, 1, 2\}$ gives $\{0, 1, 2\} P \{2\}$), $R$ fails isotonicity `(P3)`, and $B$ fails property `(P5)` (because $2 \cdot \{0, 1\} = \emptyset$ gives $\emptyset R (2 \cdot \{0, 1\})$ while $\{0, 1\} \not\subseteq \emptyset$).
   - **Counterexample and formalization**: [`rem_cor1_source_erratum`](Papers/arxiv_2412_16331/Counterexamples.lean) certifies these three failures on `AsBoolRing (Set ℕ)`; [`rem_cor1_repaired`](Papers/arxiv_2412_16331/Counterexamples.lean) supplies a valid infinite-set example satisfying all hypotheses of Lemma 2 and Theorem 5 on `Fin 2 → ℝ` with $A = \{(x, -x) : x \in \mathbb{R}\}$ and $b = (-1, 1)$.

4. **Section 3 & Appendix, System `($S^2$)`, Lemma 4, and Proposition 3 (`\label{prop_revision_1}`, `sn-article.tex`, lines 800–847, 1211–1232)**
   - **Source statement**: Lemma 4 states that in an arbitrary (possibly non-abelian) additive group $G$, if system `($S^2$)` holds without cycles, then each $a^i$ ($1 \le i \le k$) admits the representation $a^i = a^j + p_{i,1} b^1 + \dots + p_{i,m} b^m$ for some $j \in \{k+1, \dots, n\}$ and integers $p_{i,1}, \dots, p_{i,m} \ge 0$. In addition, lines 807, 811, and 842 index the $k$ shift choices as $s_1, \dots, s_m$ (writing $b^{s_m}$) rather than $s_1, \dots, s_k \in \{1, \dots, m\}$, and line 823 writes $\forall i = 1, \dots, m$ instead of $1, \dots, n$.
   - **Note**: In a non-abelian group, iterative back-substitution along `($S^2$)` yields a non-commutative word sum of elements from $\{b^1, \dots, b^m\}$, which in general cannot be collected into $a^j + p_{i,1} b^1 + \dots + p_{i,m} b^m$ even when $R$ satisfies reflexivity and `(P1)`–`(P3)`.
   - **Counterexample and formalization**: [`prop3_nonabelian_counterexample`](Papers/arxiv_2412_16331/Counterexamples.lean) exhibits a concrete cycle-free system on the discrete Heisenberg group `Additive (TauCeti.HeisenbergGroup ℤ)` with bi-invariant partial order `heisOrder` (satisfying reflexivity, `(P1)`, `(P2)`, and `(P3)`) where $a^1 = a^2 + b^1$, $a^2 = a^3 + b^2$, $a^1 P a^3$, and $b^1 I 0, b^2 I 0$, yet $a^1 \neq a^3 + p_1 b^1 + p_2 b^2$ for all $p_1, p_2 \in \mathbb{N}$. In [`IncomparableShifts.lean`](Papers/arxiv_2412_16331/IncomparableShifts.lean), [`prop3_word`](Papers/arxiv_2412_16331/IncomparableShifts.lean) provides the non-commutative nonempty list-sum representation over arbitrary `[AddGroup G]` (used to establish [`prop_revision_1`](Papers/arxiv_2412_16331/IncomparableShifts.lean) and [`thm6`](Papers/arxiv_2412_16331/IncomparableShifts.lean) without commutativity), and [`prop3_comm`](Papers/arxiv_2412_16331/IncomparableShifts.lean) records the exact multiplicity formula under `[AddCommGroup G]`.

5. **Section 3, Remark 7 (`\label{rem_thm7}`, `sn-article.tex`, lines 1072–1075)**
   - **Source statement**: *"For an illustration, modify Example 1 by replacing $B$ with the set $\{(0, 0), (-1, 1)\}$. Evidently, $A$ is stable, and each of (P1), (P3) and (P5) holds. However, because we still have $A + B = A$, (E) holds."*
   - **Note**: The intended base setting is Example 2 ($\mathbb{R}^2$, $A = \{(x, -2x) : x \in \mathbb{R}\}$) rather than Example 1 ($S_3$). Moreover, even with $A = \{(x, -2x) : x \in \mathbb{R}\}$ and $B = \{(0, 0), (-1, 1)\}$, one has $(-1, 1) \in A + B \setminus A$, so $A + B \neq A$.
   - **Verification**: [`rem_thm7`](Papers/arxiv_2412_16331/Counterexamples.lean) confirms `ex2A + remThm7B ≠ ex2A` while proving `efficientSet (· ≥ ·) (ex2A + remThm7B) = efficientSet (· ≥ ·) ex2A` together with all required hypotheses (`ex2A.Infinite`, stability, `(P1)`, `(P3)`, `(P5)`, and `incomp ![-1, 1] 0`), preserving the conclusion that finiteness of $A$ is necessary in Theorem 9 (`thm7`).

## Source & Attribution

- **Title**: *Efficient points in a sum of sets of alternatives*
- **Author(s)**: Anas Mifrani
- **Copyright**: Copyright © 2025 Anas Mifrani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16331 (`arXiv:2412.16331v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Local metadata records `arXiv:2412.16331` (submitted/updated `2025-10-27`,
  no version suffix recorded). Only compiled LaTeX material in `sn-article.tex` strictly between
  `\begin{document}` and `\end{document}` is formalized.
- **Generalizations & Discrepancies**:
  - Several results hold under strictly weaker hypotheses than written in the source (such as
    omitting the redundant `A + B ≠ A` assumption in Theorems 3–4, `(P2)` in Lemma 1, `(P3)` in
    Propositions 1 and 4, `i_j ≠ j` and `n ≥ 2` in Propositions 5–6, and `IsStable R A` in
    Theorems 9–10).
  - Five compiled-source discrepancies—concerning transfer of (P4)/(P5) and `(P2)` on
    `Order.StrictPart R`, Example 1 on `S₃` (together with Remark 6's citation of Example 1),
    Remark 3 on `AsBoolRing (Set ℕ)`, Lemma 4 in non-abelian groups, and Remark 7—are documented
    with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview & Source Correspondence

| File / Module | Mathematical Content | Source Coverage |
|:--- |:--- |:--- |
| [`../arxiv-2412.16331.lean`](Papers/arxiv_2412_16331/) (`Papers.arxiv_2412_16331`) | Public entry-point module re-exporting the entire formalization | Sections 1–5 (`sn-article.tex`) |
| [`Defs.lean`](Papers/arxiv_2412_16331/Defs.lean) | Strict dominance `Order.StrictPart R`, incomparability `incomp`, efficient set `efficientSet`, stability `IsStable`, preference axioms `(P3)`, `(P4)`, `(P5)`, `(P4')`, `(P5')`, list equivalences over `[AddGroup G]`, strict-part transfer theorems, and counterexamples on `StrictPart R` | Sections 1–2 (`sn-article.tex`, lines 168–230) |
| [`SumEquality.lean`](Papers/arxiv_2412_16331/SumEquality.lean) | `thm0`, `thm1`, finite-sum extension `rem_generalized_equality`, Yu–Ehrgott specialization on `Fin q → ℝ` (`yuEhrgott_efficientSet_add_nonpos`, `yuEhrgott_multiobjective_add_nonpos`), `thm2`, `thm3`, `lem1`, `lem2`, `cor1`, White–Berge finite kernel theorem (`thm4`, `rem_thm4_linearOrder`), and non-vacuity checks on `Fin 2 → ℝ` | Section 1 (`line 174`) & Section 3 (`lines 278–460`) |
| [`IncomparableShifts.lean`](Papers/arxiv_2412_16331/IncomparableShifts.lean) | Purely incomparable shifts (`prop1rep`, `rem_prop1_singleton`, `HasCycleS1`, `hasCycleS1_iff_simple`, `prop2`, `prop1`, `thm5`, `HasCycleS2`, `prop3_word`, `prop3_comm`, `prop_revision_1`, `prop_revision_2`, `thm6`) and shifts containing `0_G` alongside incomparable points (`prop4`, `prop4_gen`, `thm7`, `thm8`) | Section 3 (`lines 463–1177`) & Appendix Section 5 (`lines 1211–1468`) |
| [`IncomparableWitnesses.lean`](Papers/arxiv_2412_16331/IncomparableWitnesses.lean) | Joint-satisfiability and non-vacuity witnesses for Theorems 7–10 (`thm5`–`thm8`) on the non-abelian ordered group `Additive (TauCeti.HeisenbergGroup ℤ) × ℤ` (`heisProdOrder`) and on `Fin 2 → ℝ` | Section 3 (`lines 775–1177`) & Appendix Section 5 (`lines 1281–1468`) |
| [`Examples.lean`](Papers/arxiv_2412_16331/Examples.lean) | Example 1 disproof & repair (`ex1_source_erratum`, `ex1_repaired`), Example 2 (`ex2`), Remark 2 (`rem_revision_1`), and Examples 3–5 (`ex4`–`ex6`) | Section 3 Examples & Remarks (`lines 322–400`, `558–598`) |
| [`Counterexamples.lean`](Papers/arxiv_2412_16331/Counterexamples.lean) | Remark 3 disproof on `AsBoolRing (Set ℕ)` & repair (`rem_cor1_source_erratum`, `rem_cor1_repaired`), discrete Heisenberg non-abelian counterexample to Lemma 4 (`heisOrder`, `prop3_nonabelian_counterexample`), Remark 6 (`rem_thm6`), Remark 7 (`rem_thm7`), Example 6 (`ex7`), and Remark 8 (`rem_thm8`) | Section 3 (`lines 409–415`, `831–834`, `870–873`, `1072–1146`) |
