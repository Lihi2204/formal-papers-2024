# Towards a Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Saravanakumar and M. Arun, *Towards a Unified Framework for
Bioperations on $e^\star$-Open Sets in Topological Spaces* (`arXiv:2412.12554`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies and clarifications encountered while formalizing
`main.tex` (`arXiv:2412.12554`).

1. **Binary intersections of $e^\star$-open sets (Section 3, lines 140, 146–148, 193, 236, 250–251, and Corollary 4.1, line 366)**:
   In Section 3, the paper states that every $e^\star_{[\gamma,\gamma']}$-open set is $e^\star$-open
   (Proposition 3.4, line 140), deduces $e^\star O(X, \tau)_{[\mathrm{id},\mathrm{id}']} = e^\star O(X, \tau)$
   (Remarks 3.2–3.3, lines 146–148) and $e^\star O(X, \tau) = e^\star O(X, \tau)_{[\gamma,\gamma']}$
   for $e^\star_{[\gamma,\gamma']}$-regular spaces (Proposition 3.10, line 193), and
   states $e^\star\mathrm{Cl}(A) \subseteq e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ (Proposition 3.14,
   line 236), $e^\star\mathrm{Cl}(A) = e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) =
   e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$ under $e^\star_{[\gamma,\gamma']}$-regularity
   (Theorem 3.2 (1), line 250), that $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)$ is $e^\star$-closed
   (Theorem 3.2 (2), line 251), and that $Y \setminus (W \cap S)$ is $e^\star_{[\beta,\beta']}$-closed
   for $e^\star$-open $W, S$ in an $e^\star_{[\beta,\beta']}$-regular space $Y$ (Corollary 4.1,
   line 366).

   Because binary intersections of $e^\star$-open sets need not be $e^\star$-open in general, on
   the three-point space $X = \{0, 1, 2\}$ with topology $\tau = \{\emptyset, X, \{0\}, \{1\}, \{0, 1\}\}$
   (`topEx41` in `Papers/arxiv_2412_12554/Examples.lean`), the sets $\{0, 2\}$ and $\{1, 2\}$ are
   $e^\star$-open whereas their intersection $\{2\}$ is not $e^\star$-open. Taking
   $\gamma = \gamma' = \mathrm{id}$, $\{2\}$ is $e^\star_{[\mathrm{id},\mathrm{id}]}$-open without
   being $e^\star$-open (`errata_isEStarBiopen_idOp_not_isEStarOpen`),
   $e^\star\mathrm{Cl}(\{0, 1\}) = X \not\subseteq \{0, 1\} =
   e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(\{0, 1\})$, and
   $e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(\{0, 1\}) = \{0, 1\}$ is not $e^\star$-closed
   (`errata_eStarClosure_and_preClosure_not_closed`). In the formalization, the unconditional
   inclusions ($e^\star O(X, \tau) \subseteq e^\star O(X, \tau)_{[\gamma,\gamma']}$,
   $A \subseteq e^\star\mathrm{Cl}_{[\mathrm{id},\mathrm{id}]}(A) \subseteq
   e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A) \subseteq
   e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)$, and
   $e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A) \subseteq e^\star\mathrm{Cl}(A)$ under
   $e^\star_{[\gamma,\gamma']}$-regularity) are proved without extra hypotheses, while the reverse
   inclusions/equalities (`IsEStarBiopen.isEStarOpen_of_inter_closed` and companions),
   $e^\star$-closedness, and Corollary 4.1's $e^\star_{[\beta,\beta']}$-regularity branch
   (`isEStarBiContinuous_tfae_of_isEStarBiRegularSpace`) are proved under binary intersection
   closure of $e^\star$-open sets (whereas Corollary 4.1's $e^\star$-open operations branch
   `isEStarBiContinuous_tfae_of_isEStarOpenOp` holds unconditionally).

2. **Closure operation on `topEx41` in counterexamples (Example 3.6, line 268; Example 4.1, line 374; Example 4.2, line 383)**:
   On the three-point space $X = \{0, 1, 2\}$ with topology $\tau = \{\emptyset, X, \{0\}, \{1\}, \{0, 1\}\}$
   (`topEx41`), the two-point sets $\{0, 2\}$ and $\{1, 2\}$ are both $e^\star$-open and closed.
   Consequently, for $\gamma = \mathrm{closureOp}$ and $\gamma' = \mathrm{univOp}$, both $\{0, 2\}$
   and $\{1, 2\}$ are $e^\star_{[\gamma, X]}$-open, giving
   $e^\star\mathrm{Cl}_{[\gamma, X]}(\{0\}) = \{0\} = e^\star_{[\gamma, X]}\text{-}\mathrm{Cl}(\{0\})$
   and making $\mathrm{id}^{-1}(\{0, 2\})$ fail to be $e^\star_{[\mathrm{univOp},\mathrm{univOp}]}$-open.
   Replacing $\mathrm{closureOp}$ on `topEx41` with the operation `opEx41Witness` defined by
   $U^{\beta} = \{0, 2\}$ for $U = \{0\}$ and $U^{\beta} = X$ otherwise yields
   $e^\star O(X, \tau)_{[\beta, X]} = \{\emptyset, X\}$ and realizes all three counterexamples on
   the same topological space (`example_non_open_op_preClosure_not_idem`,
   `example4_1_not_isEStarBiContinuous`, `example_continuous_induced_not_isEStarBiContinuous`).

3. **Typographical clarifications**:
   - In Proposition 3.8 (line 181: $e^\star_\gamma$-open iff $e^\star_{[\gamma, \gamma']}$-open
     where $X$ is the whole-space operation), the second index $\gamma'$ represents the whole-space
     operation $X$, matching Proposition 3.11 (1) and Remark 3.6 (lines 202, 228) (`isEStarBiopen_univOp_iff`).
   - In Remark 3.8 (line 290), $e^\star\mathrm{Cl}_{[\gamma,\gamma']}(\{w_1\}) = \{a\}$
     refers to $\{w_1\}$ (`remark_strict_union_preClosure`).
   - In Definition 4.1 of $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuity
     (line 324), $f(U^\gamma \cap V^\gamma)$ stands for $f(U^\gamma \cap V^{\gamma'})$, as used
     throughout the proofs in Section 4 (`IsEStarBiContinuous`).

4. **Induced-topology continuity hypotheses (Remark 4.3, line 378)**:
   In Remark 4.3 (`IsEStarBiContinuous.continuous_eStarBiopenTopology`), continuity of $f$ with
   respect to the induced biopen collections $e^\star O(X, \tau)_{[\gamma,\gamma']}$ and
   $e^\star O(Y, \sigma)_{[\beta,\beta']}$ requires both collections to form topologies on $X$
   and $Y$. Following Remark 3.1 (line 132), the formalization makes explicit the four
   `IsEStarRegularOp` hypotheses on $\gamma, \gamma', \beta, \beta'$ needed to construct
   `eStarBiopenTopology` (while preimage openness without `IsEStarRegularOp` holds unconditionally
   in Theorem 4.1 (6)).

## Source & Attribution

- **Title**: *Towards a Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces*
- **Author(s)**: G. Saravanakumar, M. Arun
- **Copyright**: Copyright © 2024 G. Saravanakumar, M. Arun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12554 (`arXiv:2412.12554v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, remarks, and
examples in Sections 2–4 of `main.tex` (`arXiv:2412.12554`), built
on canonical `TopologicalSpace` and `TopologicalSpace.IsEStarOpen` carriers from
`PaperLib.Topology.GeneralizedOpen.EStarOpen`:

- **`Papers/arxiv_2412_12554/Defs.lean`**: operations $\gamma : e^\star O(X, \tau) \to \mathcal{P}(X)$
  (`EStarOperation`), single-operation $e^\star_\gamma$-open and $e^\star_\gamma$-closed sets,
  $e^\star$-regular (`IsEStarRegularOp`) and $e^\star$-open (`IsEStarOpenOp`) operations,
  $e^\star_{[\gamma,\gamma']}$-open sets (`IsEStarBiopen`), union stability,
  finite intersection stability and induced topology (`eStarBiopenTopology`) for
  $e^\star$-regular operations, and $e^\star_\gamma$- and $e^\star_{[\gamma,\gamma']}$-regular
  spaces.
- **`Papers/arxiv_2412_12554/Closures.lean`**: $e^\star_{[\gamma,\gamma']}$-closed sets
  (`IsEStarBiclosed`), hull closure `eStarBiclosure` (Definition 3.6), preclosure
  `eStarBiPreClosure` (Definition 3.7, Theorem 3.2), and interior
  `eStarBiInterior` with De Morgan complement dualities.
- **`Papers/arxiv_2412_12554/Functions.lean`**:
  $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous functions
  (`IsEStarBiContinuous`), the seven-property implication hierarchy, equivalence
  criteria, induced-topology continuity, composition stability,
  and $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed functions
  (`IsEStarBiClosedMap`).
- **`Papers/arxiv_2412_12554/Examples.lean`**: finite three-point topological examples and
  counterexamples from Sections 3–4, together with explicit counterexamples clarifying the role of
  binary intersection closure of $e^\star$-open sets.
