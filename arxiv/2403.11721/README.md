# Uniqueness of Packing of Three Copies of 2-Factors (`arXiv:2403.11721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On uniqueness of packing of three copies of 2-factors*
(`arXiv:2403.11721v1`), proving the complete classification of when a finite $2$-regular graph
(vertex-disjoint union of cycles) admits zero, a unique, or at least two non-isomorphic
three-copy packings into $K_n$.

## Source & Attribution

- **Title**: *On uniqueness of packing of three copies of 2-factors*
- **Author(s)**: Igor Grzelec, Tomáš Madaras, Alfréd Onderko
- **Copyright**: Copyright © 2024 Igor Grzelec, Tomáš Madaras, Alfréd Onderko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11721 (`arXiv:2403.11721v1`, 2024-03-18; arXiv math.CO)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, propositions, and theorems—including the main
  classification (`Papers.arxiv_2403_11721.main` and `main_iff`), observations, circulant
  constructions (`Theorem c2`, `Lemma k=1`), structural packing lemmas
  (`Lemma l1`, `Lemma eg`), infinite $K_5$ and $K_5$-free families, and all 50
  small $2$-factors (the 46 in Tables 1–2 plus the 4 additional $k = 3$ cases)—are proved
  **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
  axioms.
- Section 1 survey theorems from prior literature (`[BoEl]`, `[BuSc]`, `[BuSc1]`, `[Woz1]`,
  `[Otwinowska]`, `[Grzelec Wozniak]`, `[Wozniak Wojda]`, `[Wang Sauer]`) and cited external
  theorems bypassed by direct constructive arguments (`[Meszka Nedela Rosa]`, `[Heuberger]`,
  `[Dean]`, `[Aigner Brandt]`, `[OP1]`, `[OP2]`) are not axiomatized; instead,
  `Lemma k=1` and `Lemma eg` are established directly from explicit packings,
  disjoint-sum reductions, and finite-graph invariants under standard Lean axioms.
- Seven local discrepancies in `arXiv:2403.11721v1` are documented with compiling
  counterexamples and repaired constructions in [Formalization Notes](#formalization-notes) and
  [`ErrataWitnesses.lean`](Papers/arxiv_2403_11721/ErrataWitnesses.lean).

## Module Map

| File | Mathematical content & paper correspondence |
| :--- | :--- |
| [`Papers/arxiv_2403_11721.lean`](Papers/arxiv_2403_11721/) | Public module entrypoint exporting the formalization |
| [`Basic.lean`](Papers/arxiv_2403_11721/Basic.lean) | `TwoFactorVertex`, `twoFactor`, `IsThreePacking`, `IsInjectionPacking`, `packingGraph`, `HasThreePacking`, `HasUniqueThreePacking`, `HasTwoDistinctThreePackings`, `HasOberwolfachSolution`, Observation `existence`, Observation `uniqueness`, small non-packability (`C_3,C_4,C_5,C_6,2C_3`) |
| [`ConnectedPacking.lean`](Papers/arxiv_2403_11721/ConnectedPacking.lean) | Component-merging swap (`Lemma l1`), disjoint-sum two-packing lemma, uniqueness for `C_7, C_8, C_3 \cup C_4, C_4 \cup C_4, C_3 \cup C_5, 3C_3` |
| [`Circulants.lean`](Papers/arxiv_2403_11721/Circulants.lean) | Bipartite circulant characterization (`Theorem c2`), 3-Hamiltonian-cycle circulant packings & non-isomorphisms for `C_n` (`n \ge 9`, `Lemma k=1`) |
| [`FamiliesK5.lean`](Papers/arxiv_2403_11721/FamiliesK5.lean) | Section 4 $K_5$-containing three-packings (`fig1`–`fig3`, even subdivision) for `C_3 \cup C_x, C_4 \cup C_x, C_5 \cup C_x, C_6 \cup C_x, 2C_3 \cup C_x` (`x \ge 11`) |
| [`K5FreeSubdivision.lean`](Papers/arxiv_2403_11721/K5FreeSubdivision.lean) | Section 4 Observation `obs: extension_K5_free`, iterated matching subdivision, and `C_3 \to C_4,C_5,C_6` extension |
| [`FamiliesK5Free.lean`](Papers/arxiv_2403_11721/FamiliesK5Free.lean) | Section 4 $K_5$-free three-packings (`figa`–`figf`) for the five families (`x \ge 11`) |
| [`SmallCases.lean`](Papers/arxiv_2403_11721/SmallCases.lean) | Section 5 Tables 1–2 and Figures 4–6: non-isomorphic three-copy packings for all 46 tabled small $2$-factors and 4 additional $k = 3$ cases |
| [`ErrataWitnesses.lean`](Papers/arxiv_2403_11721/ErrataWitnesses.lean) | Compiling counterexamples for the seven discrepancies in `arXiv:2403.11721v1` |
| [`MainTheorem.lean`](Papers/arxiv_2403_11721/MainTheorem.lean) | Unified `lemma_k1`, non-circular `lemma_eg`, Section 4 non-uniqueness, and `Theorem main` (`main`, `main_iff`) |
| [Formalization Notes](#formalization-notes) | Formalization notes and verified discrepancies in `arXiv:2403.11721v1` |

## Formalization Notes

All notes below refer strictly to the compiled source of `arXiv:2403.11721v1`
(`main.tex` and Figures `fig1.eps`, `figd.eps`, dated 2024-03-18).
None affect the validity of the main classification (`Theorem main`).

---

### 1. Circulant family $C_n(1, 4, 5)$ (`main.tex:181`, Section 2)

- **Source text**: Line 181 asserts that for every $n \ge 9$ with $n \ne 11$ and $4 \nmid n$, the graphs
  $C_n(1, 2, 3)$ (claimed $\chi = 5$) and $C_n(1, 4, 5)$ (claimed $6$-regular with $\chi \in \{3, 4\}$)
  are non-isomorphic $6$-regular circulants on $n$ vertices, and that $C_{11}(1, 4, 5)$ has $\chi = 4$
  while $C_{11}(1, 2, 3)$ has $\chi = 6$.
- **Discrepancy**:
  1. For $n = 9$, $-4 \equiv 5 \pmod 9$, so $\{ \pm 1, \pm 4, \pm 5 \} \pmod 9 = \{1, 4, 5, 8\}$ has size $4$:
     $C_9(1, 4, 5)$ is $4$-regular rather than $6$-regular.
  2. For $n = 10$, $5 = 10/2$ is an involution in $\mathbb{Z}_{10}$, so
     $\{ \pm 1, \pm 4, \pm 5 \} \pmod{10} = \{1, 4, 5, 6, 9\}$ has size $5$: $C_{10}(1, 4, 5)$ is
     $5$-regular rather than $6$-regular.
  3. For $n \in \{11, 13, 14\}$, multiplication by $2 \in \mathbb{Z}_{11}^\times$ or
     $3 \in \mathbb{Z}_{13}^\times, \mathbb{Z}_{14}^\times$ maps $\{1, 4, 5\}$ to $\{\pm 1, \pm 2, \pm 3\}$,
     giving $C_{11}(1, 4, 5) \cong C_{11}(1, 2, 3)$ ($\chi = 6$),
     $C_{13}(1, 4, 5) \cong C_{13}(1, 2, 3)$ ($\chi = 5$), and
     $C_{14}(1, 4, 5) \cong C_{14}(1, 2, 3)$ ($\chi = 5$).
  4. For $n = 17$, multiplication by $4 \in \mathbb{Z}_{17}^\times$ maps $\{1, 4, 5\}$ to
     $\{\pm 1, \pm 3, \pm 4\}$, giving $C_{17}(1, 4, 5) \cong C_{17}(1, 3, 4)$ ($\chi = 5$).
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_C9_145_not_six_regular`, `erratum_C9_145_isRegularOfDegree_four`,
  `erratum_C10_145_not_six_regular`, `erratum_C10_145_isRegularOfDegree_five`,
  `erratum_C11_145_iso_C11_123`, `erratum_C11_145_chromaticNumber`,
  `erratum_C13_145_iso`, `erratum_C14_145_iso`, `erratum_C17_145_iso`.
- **Repaired formalization (`Circulants.lean`)**: Replaces $C_n(1, 4, 5)$ by $C_n(1, 2, 4)$ for all
  $n \ge 9$ with $4 \nmid n$, proved via explicit Hamiltonian decompositions and non-isomorphism
  separations (`exists_isThreePacking_circulant_oneTwoThree`,
  `exists_isThreePacking_circulant_oneTwoFour`, `isEmpty_iso_circulant_oneTwoThree_oneTwoFour_nine`,
  `isEmpty_iso_circulant_oneTwoThree_oneTwoFour_ten`,
  `isEmpty_iso_circulant_oneTwoThree_oneTwoFour`).

---

### 2. $K_5$-containing packing of $C_6 \cup C_{11}$ (`main.tex:226-238`, Figure `fig1.eps`)

- **Source text / figure**: In the `C_6 \cup C_{11}` panel of Figure 1 (`fig1.eps`), the drawn
  blue $6$-cycle is $(v_2, v_{15}, v_{12}, v_{14}, v_{16}, v_{11})$, while the red $11$-cycle uses
  the path $v_{15} v_2 v_{14}$.
- **Discrepancy**: The edge $v_2 v_{15}$ appears in both the red $11$-cycle and the drawn blue
  $6$-cycle, and the edge $v_{15} v_{11}$ is omitted from the drawn blue $6$-cycle. Hence the
  literal Figure 1 factors do not form a valid three-copy packing.
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_fig1_C6_C11_factors_iso`, `erratum_fig1_C6_C11_edge_collision`,
  `erratum_fig1_C6_C11_not_packing`.
- **Repaired formalization (`FamiliesK5.lean`)**: Replaces the blue $6$-cycle with
  $(v_2, v_{16}, v_{14}, v_{12}, v_{15}, v_{11})$, preserving pairwise edge-disjointness, the
  $K_5$ on $\{v_5, \dots, v_9\}$, and the upper-part extensions for all $x \ge 11$
  (`exists_k5_threePacking_C6_Cx`).

---

### 3. Black path endpoint in $C_3 \cup C_{11+4t}$ (`main.tex:295`, Section 4)

- **Source text**: For the $K_5$-free packing of $C_3 \cup C_{11+4t}$ ($t \ge 1$), line 295 writes
  the first added black path as $v_3(a_i)_{i=1}^t v_9$.
- **Discrepancy**: Because edge $v_3 v_4$ was deleted at line 295, terminating the first black path
  at $v_9$ instead of $v_4$ leaves $v_4$ with degree $1$ and $v_9$ with degree $3$ in the black
  factor, so the black factor is not $2$-regular (whereas Figure `figb.eps` correctly depicts
  $v_3(a_i)_{i=1}^t v_4$).
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_L295_black_not_two_regular`, `erratum_L295_black_iso_empty`,
  `erratum_L295_black_gen_iso_empty`.
- **Repaired formalization (`FamiliesK5Free.lean`)**: Uses the black path $v_3(a_i)_{i=1}^t v_4$,
  yielding a valid $K_5$-free three-packing for all $t \ge 1$ (`exists_k5Free_threePacking_C3_Cx`).

---

### 4. $3$-degeneracy argument for $H - a_1$ (`main.tex:313`, Section 4)

- **Source text**: Line 313 claims that the subgraph $H - a_1$ (induced on new vertices and their
  neighbors in the $C_3 \cup C_{11+4t}$ construction, with $a_1$ removed) is $3$-degenerate, via the
  elimination ordering $v_{12}, v_{13}, v_3, v_{10}, v_8, v_5, c_1, d_1, \dots, c_t, d_t, v_9, b_1,
  a_2, b_2, \dots, a_t, b_t, v_4$.
- **Discrepancy**:
  1. For $t \ge 3$, $H - a_1$ is not $3$-degenerate: the $10$-vertex induced core
     $\{a_2, a_3, b_2, b_3, c_2, c_3, d_2, d_3, v_4, v_9\}$ has minimum induced degree at least $4$,
     so no $3$-degeneracy ordering exists.
  2. Already for $t = 2$, the vertex ordering given at line 313 fails $3$-degeneracy (both in
     elimination order at $c_2$ and in forward order at $v_4$).
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_L313_not_three_degenerate`, `erratum_L313_ordering_fails_t2`.
- **Repaired formalization (`FamiliesK5Free.lean`)**: Proves $K_5$-freeness of the constructed
  $C_3 \cup C_{11+4t}$ packings directly for all $t \ge 1$ via a periodic proper $4$-coloring
  (`exists_k5Free_threePacking_C3_Cx`).

---

### 5. Blue path attachments in $2C_3 \cup C_{11+4t}$ (`main.tex:356`, Figure `figd.eps`, Section 4)

- **Source text / figure**: Line 354 removes the blue edges $v_3 v_{10}$ and $v_4 v_9$, whereas
  line 356 and Figure `figd.eps` add the blue paths $v_{11}(b_i a_i)_{i=1}^t v_4$ and
  $v_5(c_i d_i)_{i=1}^t v_{10}$.
- **Discrepancy**: Attaching the blue paths to $v_{11}$ and $v_5$ instead of $v_3$ and $v_9$ leaves
  $v_3$ and $v_9$ with degree $1$ and $v_{11}$ and $v_5$ with degree $3$ in the blue factor.
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_L356_blue_not_two_regular`, `erratum_L356_blue_iso_empty`.
- **Repaired formalization (`FamiliesK5Free.lean`)**: Attaches the blue paths as
  $v_3(a_i b_i)_{i=1}^t v_{10}$ and $v_9(d_i c_i)_{i=1}^t v_4$
  (`exists_k5Free_threePacking_two_C3_Cx`).

---

### 6. Third matching edge in $2C_3 \cup C_{11+4t}$ (`main.tex:373`, Section 4)

- **Source text**: Line 373 applies `Observation obs: extension_K5_free` to the third matching
  $v_6 v_7$ (black), $v_5 v_8$ (blue), and $v_9 v_{17}$ (red) for $q \in \{1, 2, 3\}$.
- **Discrepancy**: When $t \ge 1$, the red edge $v_9 v_{17}$ was removed at line 354 and replaced by
  the red path $v_9(a_i c_i)_{i=1}^t v_{17}$, so $v_9 v_{17}$ is absent from the red factor of
  $2C_3 \cup C_{11+4t}$. (For $t = 0$, $v_9 v_{17}$ is present.)
- **Counterexamples (`ErrataWitnesses.lean`)**:
  `erratum_L373_red_edge_absent`, `erratum_L373_red_iso_twoFactor`.
- **Repaired formalization (`FamiliesK5Free.lean`)**: Replaces the third matching with the valid
  edge-disjoint matching $v_6 v_7$ (black), $v_5 v_8$ (blue), and $v_{12} v_{17}$ (red)
  (`exists_k5Free_threePacking_two_C3_Cx`).

---

### 7. Omitted $k = 3$ small cases (`main.tex:205-212` and Table 2, Sections 3 & 5)

- **Source text**: Lines 205–212 assert that for $k = 3$ and $G = C_{n_1} \cup C_{n_2} \cup C_{n_3}$
  ($n_1 \le n_2 \le n_3$), dividing $G$ into $G_1 = C_{n_1} \cup C_{n_2}$ and $G_2 = C_{n_3}$
  provides three-copy packings of both $G_1$ and $G_2$ (hence two distinct three-copy packings by
  `Lemma l1`) except for $2C_3 \cup C_x$ ($x \ge 3$) and twelve listed $2$-factors
  ($C_3 \cup 2C_4$, $C_3 \cup C_4 \cup C_5$, $C_3 \cup C_4 \cup C_6$, $3C_4$, $2C_4 \cup C_5$,
  $2C_4 \cup C_6$, $C_4 \cup 2C_5$, $C_4 \cup C_5 \cup C_6$, $3C_5$, $2C_5 \cup C_6$,
  $C_5 \cup 2C_6$, $3C_6$); Section 5 (line 381 and Table 2) gives packings for $46$ small
  $2$-factors.
- **Discrepancy**: Among triples $(n_1, n_2, n_3)$ with $3 \le n_1 \le n_2 \le n_3 \le 6$ and
  $(n_1, n_2) \ne (3, 3)$, there are $16$ cases rather than $12$: the four remaining triples
  $C_3 \cup 2C_5$, $C_3 \cup C_5 \cup C_6$, $C_3 \cup 2C_6$, and $C_4 \cup 2C_6$ satisfy
  $n_3 \le 6$, so `Lemma k=1` yields no three-copy packing of $G_2 = C_{n_3}$ (and in fact
  no split into two nonempty sub-$2$-factors produces three-copy packings on both parts, because
  one part must be a single cycle of length at most $6$). All four are omitted from both lines
  206–211 and Table 2.
- **Counterexamples (`ErrataWitnesses.lean`)**: `erratum_L205_no_packing_split`.
- **Repaired formalization (`SmallCases.lean`, `MainTheorem.lean`)**: Explicit pairs of
  non-isomorphic three-copy packings are proved in
  `hasTwoDistinctThreePackings_C3_two_C5`, `hasTwoDistinctThreePackings_C3_C5_C6`,
  `hasTwoDistinctThreePackings_C3_two_C6`, and `hasTwoDistinctThreePackings_C4_two_C6`, covering all
  $16$ cases in `twoDistinct_sorted_triple`.
