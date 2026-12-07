# Multi-EGS-Groups: Exponent of Congruence Quotients (`arXiv:2403.13715`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*
(`arXiv:2403.13715`, *Monatshefte für Mathematik*, 2024; compiled LaTeX source in
`main.tex`). All definitions, intermediate lemmas, propositions,
and theorems in the paper—including the cited auxiliary structural theorems on GGS-groups, regular
$p$-groups, periodicity, and infiniteness—are formalized and proved in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multi-EGS-groups: exponent of congruence quotients*
- **Author(s)**: Elena Maini
- **Copyright**: Copyright © 2024 Elena Maini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13715 (`arXiv:2403.13715v1`); DOI: https://doi.org/10.1007/s00605-024-02045-y; Monatshefte für Mathematik (Rank #193)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Main Theorem (`Theorem A`)**: For any prime $p$ and any multi-EGS-group
  $K \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$, the depth-$n$ congruence quotient $K_n = K / \mathrm{St}_K(n)$ ($n \ge 1$) satisfies
  $$\exp(K_n) = \begin{cases} p^{\lfloor (n + 1) / 2 \rfloor} & \text{if } K \text{ is periodic}, \\ p^n & \text{otherwise.} \end{cases}$$
  Formalized in `Papers.arxiv_2403_13715.exponent_congruenceQuotient_of_isMultiEgsGroup`.
- **Asymptotic Exponent Limit**: Every multi-EGS-group is infinite and fails
  to have finite exponent (`not_exponentExists_of_isMultiEgsGroup`), with $\exp(K_n) \to \infty$
  (`tendsto_exponent_congruenceQuotient_atTop_of_isMultiEgsGroup`) and $\exp_{\mathbb{N}_\infty}(K_n) \to \exp_{\mathbb{N}_\infty}(K) = \top$
  (`enatExponent_eq_top_of_isMultiEgsGroup`, `tendsto_enatExponent_congruenceQuotient_of_isMultiEgsGroup`).
- **Cited Structural Prerequisites Proved Under Standard Lean Axioms**:
  - Depth-$2$ regular $p$-group exponent criterion (`Group.IsRegularPGroup.exponent_eq_prime_of_closure`
    and `IsPGroup.isRegularPGroup_of_natCard_le_pow_self` in `PaperLib.GroupTheory.PGroup.Regular`).
  - Periodicity characterization of multi-EGS-groups and GGS-groups (`isMulTorsion_multiEgsGroup_iff`,
    `isMulTorsion_ggsGroup_iff`).
  - First-level section surjectivity, infiniteness, affine conjugacy reduction to $e_0 = 1$, and
    lower central series quotient calculus modulo $\gamma_3(G)$ (`Papers.arxiv_2403_13715.GgsStructure`).
  - Regular branching of GGS-groups over $\gamma_3(G)$ when $e$ is non-constant and over $\gamma_2(G)$
    when $e$ is non-symmetric (`Papers.arxiv_2403_13715.GgsBranching`).
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

| Module | Mathematical Content | Source Labels |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_13715/Basic.lean` | Rooted cycle $a$, section conjugation & $p$-th powers, directed automorphisms $B^{(j)}$ | `\label{EQconjugatebya}`, `\label{Z1}` |
| `Papers/arxiv_2403_13715/MultiEgs.lean` | Multi-EGS, multi-GGS, GGS, Gupta–Sidki groups, ray shifts, Sylow bound $\Gamma$ | `\label{D1}`, `\label{EQtrivialbound}` |
| `Papers/arxiv_2403_13715/CongruenceTwo.lean` | Cyclic zero-extensions, order $\lvert K_2 \rvert = p^{t+1}$, regular $p$-group bound | `\label{L11}`, `\label{C10}` |
| `Papers/arxiv_2403_13715/NonPeriodic.lean` | Zero-sum hyperplane $V$, periodicity iff, non-periodic lower bound & Theorem A | `\label{P}`, `\label{THMmain_nonperiodic}` |
| `Papers/arxiv_2403_13715/GgsStructure.lean` | Section surjectivity, infiniteness, $e_0 = 1$ reduction, $G/\gamma_3(G)$ calculus | `G` infinite, Lemma `\label{L5}` prerequisites |
| `Papers/arxiv_2403_13715/GgsBranching.lean` | Branching of GGS-groups over $\gamma_3(G)$ and $\gamma_2(G)$ | Lemma `\label{L5}` branching steps |
| `Papers/arxiv_2403_13715/Periodic.lean` | Lemma `\label{L5}`, Prop. `\label{C12}`, Theorem A, limit divergence, concrete witnesses | `\label{L22}`, `\label{EQlimiteG_n}` |
| `Papers/arxiv_2403_13715.lean` | Root module re-exporting all seven formalization modules | All |

General tree-automorphism and $p$-group infrastructure reused by this formalization lives in
`PaperLib.GroupTheory.GroupAction.BranchGroup.CongruenceQuotient` and
`PaperLib.GroupTheory.PGroup.Regular`.

## Verification

Verified on Lean `v4.36.0` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via scoped `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system 'Papers.arxiv_2403_13715'`, and
`lake exe axioms --module 'Papers.arxiv_2403_13715'`.
