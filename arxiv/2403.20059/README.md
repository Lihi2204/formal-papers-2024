# Formalization of `arXiv:2403.20059v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Calderini, Roberto Civino, and Riccardo Invernizzi,
*Optimal s-boxes against alternative operations and linear propagation* (`arXiv:2403.20059v3`).

## Source & Attribution

- **Title**: *Optimal s-boxes against alternative operations and linear propagation*
- **Author(s)**: Marco Calderini, Roberto Civino, Riccardo Invernizzi
- **Copyright**: Copyright © 2025 Marco Calderini, Roberto Civino, Riccardo Invernizzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.20059 (`arXiv:2403.20059v3`); DOI: https://doi.org/10.1016/j.disc.2025.114870; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and
cryptographic S-box tables in `arXiv:2403.20059v3` (Sections 1–4 and
Appendix A) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms.

Four statements in `arXiv:2403.20059v3` are false as literally written; each has a
compiled Lean counterexample and a repaired theorem documented in
[Formalization Notes](#formalization-notes).

Non-theorem empirical simulation sections (the randomized 150-run differential-trail plot
Figure 1 in Section 4 and the empirical 8-bit S-box tables Tables 3–5 in Appendix A.1) are
not mathematical theorems; the underlying algebraic SPN weak-key propagation properties and the
Section 4 S-box $\gamma$ ($\gamma \in G_0$, $\delta_\gamma = 4$, $\delta^\circ_\gamma = 16$,
and probability-one $\circ$-differential round propagation for weak keys and $\lambda \in H_\circ$)
are proved formally.

## Module Map

### Local Helper Module (`Papers/arxiv_2403_20059/`)

- `Papers/arxiv_2403_20059/Idea2LocalHelpers.lean`:
  General difference distribution tables (`BooleanFunction.ddtEntry`), differential uniformity
  (`BooleanFunction.differentialUniformity`), almost perfect nonlinear (APN) maps, and
  invariance under affine equivalence (`BooleanFunction.AreAffineEquivalent`).

### Paper Modules (`Papers/arxiv_2403_20059/`)

All paper declarations live in `namespace Papers.arxiv_2403_20059` and are re-exported by
`Papers/arxiv_2403_20059.lean`.

| Module | Paper Section | Key Formalized Results |
|---|---|---|
| `Idea2LocalHelpers.lean` | Preliminaries | General difference distribution tables (`BooleanFunction.ddtEntry`), differential uniformity (`BooleanFunction.differentialUniformity`), APN maps, and affine-equivalence invariance (`BooleanFunction.AreAffineEquivalent`). |
| `AltOperation.lean` | Section 1.2 & Section 2 | Regular elementary abelian $2$-subgroups $T_\circ \le \mathrm{AGL}(V, +)$, alternative sum $\circ$, vector space `WithAltOp`, dual condition $T_+ < \mathrm{AGL}(V, \circ)$, weak-key subspace $W_\circ$, dimension bounds (Equation (1)), induced alternating product $\cdot$ and Proposition 1 (algebraic items), automorphism group $H_\circ$, Remark on $\mathrm{Aut}(V, +, \cdot)$, Lemma 1, Lemma 2. |
| `DefiningMatrix.lean` | Section 1.2 | Canonical block form (Equation (2)), defining matrix $\Theta_\circ$, Theorem 1.1, coordinate product formula and span characterization of Proposition 1, `errorSet = errorSubspace` for $n - d \le 3$, and Note 1 counterexample ($n = 10, d = 6$). |
| `ParallelAut.lean` | Section 2 | Single-block classification Theorem 2.1, parallel operations $\circ = (\circ_1, \dots, \circ_b)$, conjugacy Theorem 2.2, parallel conjugacy Theorem 2.3, and the single-sum reduction remark in Section 2. |
| `ParallelAutMultiBlock.lean` | Section 2 | Multi-block matrix decomposition (`blockA`–`blockD`, `assembleFullBlockMatrix`) and main classification Theorem 2.4 for $H_\circ$ of parallel codimension-2 operations. |
| `SBoxTables.lean` | Section 3 & Section 4 | MSB-first encoding `BitVec4 ≃ Fin 16`, all 16 Leander–Poschmann optimal $4$-bit representatives $G_0, \dots, G_{15}$ (Table 1) with bijectivity and $\delta_{G_i} = 4$, Section 4 S-box $\gamma$ with bijectivity, $\gamma \sim_{\mathrm{aff}} G_0$, and $\delta_\gamma = 4$. |
| `OptimalSBoxes.lean` | Section 3 | Alternative DDT `altDDTEntry` and $\delta^\circ_f$, Proposition 2 (structural classification and exact count of `105` non-classical subgroups vs. `106` total, Note 2). |
| `OptimalSBoxesInvariance.lean` | Section 3.1 | Proposition 3 (repaired formula + Note 3 counterexample), Proposition 4 ($H_\circ$-coset invariance), linear isomorphism remark, and non-existence of $4$-bit permutations with $\delta^\circ_f \in \{2, 14\}$. |
| `SPNExperiment.lean` | Section 4 | Concrete $4$-bit operation defined by $\mathbf{b} = (0, 1)$, proof that $\delta^\circ_\gamma = 16$, $16$-bit parallel operation, and deterministic $\circ$-differential propagation through an SPN round for $\lambda \in H_\circ$ and weak round keys. |
| `CodimThree.lean` | Appendix A | Error-space dimension Proposition 5 ($\dim U_\circ \in \{2, 3\}$ for $d = s - 3$), compatibility equations `codimThreeCompat`, Theorem A.1, and Note 4 disproof of the unordered double sum. |
| `CodimThreeExamples.lean` | Appendix A | Explicit $6$-bit examples in Appendix A: $\dim(U_\circ) = 3$ ($|H_\circ| = 86016$) and $\dim(U_\circ) = 2$ (unsolvable invertible matrix $A$ and $|H_\circ| = 49152$). |
| `CodimThreeConjugacy.lean` | Appendix A | General $6$-bit size formula for $\dim(U_\circ) = 3$, conjugacy classification Theorem A.2, and Corollary 1 on conjugacy of $H_\circ$ and $H_\diamond$. |

## Verification

Build and check all modules with:

```bash
lake build --no-ansi -q Papers.arxiv_2403_20059.Idea2LocalHelpers Papers.arxiv_2403_20059
lake exe runLinter --no-build Papers.arxiv_2403_20059.Idea2LocalHelpers Papers.arxiv_2403_20059
lake exe module-system Papers.arxiv_2403_20059.Idea2LocalHelpers Papers.arxiv_2403_20059
lake exe axioms --module Papers.arxiv_2403_20059
```

## Formalization Notes

This section records statements and formulas in Marco Calderini, Roberto Civino, and Riccardo Invernizzi,
*Optimal s-boxes against alternative operations and linear propagation* (`arXiv:2403.20059v3`),
that are false as literally written under the paper's standing assumptions, together with our Lean
counterexamples and repaired theorems.

### 1. Error set $U_\circ$ vs. linear span of the defining vectors (Section 1.2, Proposition 1)

- **Source statement**: The paper defines the error space as the set of pure products
  $U_\circ := \{ a \cdot b : a, b \in V \}$ and then asserts in
  Proposition 1 (fourth bullet) that "$U_\circ$ is
  composed of all possible vectors $w \in W_\circ$ whose last $d$ components are
  $\mathbb{F}_2$-linear combinations of the defining vectors $\mathbf{b}_{ij}$".
- **Why it is false as stated**: The set of pure products $\{a \cdot b : a, b \in V\}$ is
  strictly contained in its $\mathbb{F}_2$-linear span whenever $n - d \ge 4$ and the
  $\binom{n-d}{2}$ off-diagonal vectors $\mathbf{b}_{ij}$ are linearly independent (analogous to
  decomposable vs. general bivectors in $\bigwedge^2 \mathbb{F}_2^{n-d}$).
- **Counterexample in Lean**: In `Papers/arxiv_2403_20059/DefiningMatrix.lean` for $n = 10$ and
  $d = 6$ ($n - d = 4$), we construct `erratum1Theta` (satisfying zero diagonal, symmetry, and
  column $\mathbb{F}_2$-linear independence) and the vector `erratum1Vec` with tail
  $e_1 + e_2 = \mathbf{b}_{12} + \mathbf{b}_{34}$, and prove both
  `erratum1Vec_mem_errorSubspace` (`erratum1Vec ∈ span(U_∘)`) and
  `erratum1Vec_not_mem_errorSet` (`∀ x y, x · y ≠ erratum1Vec`).
- **Repaired statement**:
  1. In general, the linear span `errorSubspace hT = Submodule.span (ZMod 2) (errorSet hT)` is
     precisely the set of $w \in W_\circ$ whose tail lies in the $\mathbb{F}_2$-span of the
     $\mathbf{b}_{ij}$ (`mem_errorSubspace_iff_tailVec_mem_definingSpan`).
  2. When $n - d \le 3$ (which covers all cases used in Sections 2–5, including $d = s - 2$ and
     $d = s - 3$), every vector in the span is already a single pure product
     (`errorSet_eq_errorSubspace_of_sub_le_three`).

### 2. Counting regular elementary abelian $2$-subgroups in $\mathrm{AGL}(\mathbb{F}_2^4, +)$ (Section 3, Proposition 2)

- **Source statement**: Proposition 2 states: "There exist 105 elementary abelian
  regular subgroups $T_\circ$ in $\mathrm{AGL}(\mathbb{F}_2^4, +)$. Furthermore, each of them
  satisfies $T_+ < \mathrm{AGL}(\mathbb{F}_2^4, \circ)$ and $\dim W_\circ = s - 2 = 2$."
- **Why it is false as stated**: The classical XOR translation subgroup $T_+$ itself is a
  regular elementary abelian $2$-subgroup of $\mathrm{AGL}(\mathbb{F}_2^4, +)$, and it has
  $\dim W_+ = 4 \neq 2$. Including $T_+$, there are $106$ regular elementary abelian
  $2$-subgroups in $\mathrm{AGL}(\mathbb{F}_2^4, +)$, of which $105$ are non-classical
  ($T_\circ \neq T_+$).
- **Counterexample in Lean**: In `Papers/arxiv_2403_20059/OptimalSBoxes.lean`,
  `finrank_weakKeySubspace_xorTranslationSubgroup_bitVec4` proves $\dim W_+ = 4$ for
  $T_+ \le \mathrm{AGL}(\mathbb{F}_2^4, +)$, and
  `card_regularElemAbelianTwoSubgroup_bitVec4` proves the total cardinality is `106`.
- **Repaired statement**: Restricting to non-classical subgroups $T_\circ \neq T_+$, every such
  subgroup satisfies $T_+ < \mathrm{AGL}(\mathbb{F}_2^4, \circ)$ and $\dim W_\circ = 2$
  (`prop_dim4alt_structure`), and there are exactly $105$ such subgroups
  (`card_nonclassical_regularElemAbelianTwoSubgroup_bitVec4`).

### 3. Affine invariance formula for $\delta^\circ_f(a, b)$ (Section 3.1, Proposition 3)

- **Source statement**: Proposition 3 states that for $f \in \mathrm{Sym}(\mathbb{B})$
  and $g_1, g_2 \in \mathrm{AGL}(\mathbb{B}, \circ)$,
  $$\delta^\circ_{g_1 f g_2}(a, b) = \delta^\circ_f(g_2(a), g_1^{-1}(b)).$$
- **Why it is false as stated**: There are two errors in the right-hand side:
  1. Under the paper's postfix convention $x(g_1 f g_2) = g_2(f(g_1(x)))$, the input difference
     $a$ is transformed by $g_1$ and the output difference $b$ by $g_2^{-1}$, not $g_2$ and
     $g_1^{-1}$ (note that the proof of the immediately following Proposition 4 uses the
     right-hand side $(a h_2, b h_1^{-1})$ with $g_2'$ on the input and $g_1'$ on the output).
  2. For general affine maps $g_1, g_2 \in \mathrm{AGL}(\mathbb{B}, \circ)$ with nonzero
     translation constants, differences transform by the linear parts $g_1^{\mathrm{lin}},
     (g_2^{\mathrm{lin}})^{-1}$ rather than the affine maps $g_1, g_2^{-1}$ themselves.
- **Counterexample in Lean**: In `Papers/arxiv_2403_20059/OptimalSBoxesInvariance.lean`,
  `exists_altDDTEntry_comp_altAffineEquiv_ne_paper_rhs` exhibits $f = \mathrm{id}$,
  $g_1 = \tau_c$ (translation by the all-ones vector $c \neq 0$), $g_2 = \mathrm{id}$, and
  $a = b = 0$ on $\mathbb{F}_2^4$, where the left-hand side is $16$ while the paper's right-hand
  side evaluates to $0$.
- **Repaired statement**: `altDDTEntry_comp_altAffineEquiv` proves
  $$\delta^\circ_{g_2 \circ f \circ g_1}(a, b) = \delta^\circ_f(g_1^{\mathrm{lin}}(a), (g_2^{\mathrm{lin}})^{-1}(b)),$$
  from which the invariance of the $\circ$-differential uniformity
  $\delta^\circ_{g_2 \circ f \circ g_1} = \delta^\circ_f$ follows
  (`altDifferentialUniformity_comp_altAffineEquiv`).

### 4. Double-sum indexing in the $d = s - 3$ compatibility equations (Appendix A, Theorem A.1)

- **Source statement**: Theorem A.1 (and its proof) writes the compatibility equations as
  $$\mathbf{b}_{ij} D = \sum_{k_1, k_2 = 1}^3 (A_{i k_1} A_{j k_2} + A_{i k_2} A_{j k_1}) \mathbf{b}_{k_1 k_2}$$
  for $1 \le i, j \le 3$, $i \neq j$. (The proof also prints $u_{ij}$ instead of $u_{k_1 k_2}$ inside
  the sum.)
- **Why it is false as stated**: Since $\mathbf{b}_{k_1 k_2} = \mathbf{b}_{k_2 k_1}$ and
  $\mathbf{b}_{kk} = \mathbf{0}$, every unordered pair $\{k_1, k_2\}$ with $k_1 \neq k_2$ appears
  twice in the full double sum $\sum_{k_1, k_2 = 1}^3$, with the identical symmetric coefficient
  $A_{i k_1} A_{j k_2} + A_{i k_2} A_{j k_1}$. Over $\mathbb{F}_2$ (characteristic $2$), the
  entire right-hand side vanishes identically!
- **Counterexample in Lean**: In `Papers/arxiv_2403_20059/CodimThree.lean`,
  `erratum4_symm_double_sum_eq_zero` proves that for every zero-diagonal symmetric $\Theta$ and
  every $3 \times 3$ matrix $A$ over $\mathbb{F}_2$, the unordered double sum
  $\sum_{k_1, k_2 \in \mathrm{Fin}\, 3} (A_{i k_1} A_{j k_2} + A_{i k_2} A_{j k_1}) \mathbf{b}_{k_1 k_2}$
  equals $0$ (whereas $\mathbf{b}_{ij} D \neq 0$ for any invertible $D$ and nonzero
  $\mathbf{b}_{ij}$).
- **Repaired statement**: Summing over ordered pairs $1 \le k_1 < k_2 \le 3$ (equivalently
  $\sum_{k_1, k_2 = 1}^3 A_{i k_1} A_{j k_2} \mathbf{b}_{k_1 k_2}$ without the extra symmetrized
  term) yields the true compatibility condition `codimThreeCompat`, under which
  Theorem A.1 holds (`thm_caratt_ho_n3_matrix`, `thm_caratt_ho_n3`).
