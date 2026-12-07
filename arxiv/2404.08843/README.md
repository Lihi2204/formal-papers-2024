# Formalization of `arXiv:2404.08843` (*Mal'tsev products of varieties, II*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mal'tsev products of varieties, II*
- **Author(s)**: Tomasz Penza, Anna B. Romanowska
- **Copyright**: Copyright © 2022–2024 Tomasz Penza, Anna B. Romanowska (retained under CC BY 4.0; journal version published in *Algebra Universalis* 2022, preprint `arXiv:2404.08843v1` posted April 2024).
- **Source**: https://arxiv.org/abs/2404.08843v1 (`arXiv:2404.08843v1`); DOI: https://doi.org/10.1007/s00012-022-00777-2; *Algebra Universalis* 83, Article no. 21 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the compiled mathematical content** of Tomasz Penza and Anna B. Romanowska, *"Mal'tsev products of varieties, II"* (`Maltsev_II.tex`, lines 1–814 through `\end{document}`; lines 815–1628 after `\end{document}` are a duplicated tail omitted from compilation).

- **Discrepancies and repairs**: Two minor statement discrepancies in Section 6 of the source (Example 6.2 on $\mathcal{C}_k$ for $k \ge 4$ and equation (6.2) for unused variables) are formally disproved under standard Lean axioms and replaced with sharp repaired theorems; see [Formalization Notes](#formalization-notes).
- **Generalizations**: Several results strictly generalize the source by dropping redundant hypotheses (`W.IsNontrivial` in Corollaries 5.2 and 5.5, `V.IsIdempotent` and `W ⊆ U` in Theorem 2.6, and `[IsEmpty (L.Functions 0)]` in the independent-variety join product decomposition `exists_equiv_prod_of_mem_varietyJoin` as well as Section 6 `existsUnique_isSubuniverse_equivClass_of_isPurelyPolarized`, `maltsevProduct_isEquationalVariety_of_isPurelyPolarized`, and `maltsevProduct_constAlgVariety_isEquationalVariety`) and by covering the degenerate zero-function-symbol case in `maltsevProduct_constAlgVariety_isEquationalVariety`.

## Canonical Carriers

All definitions and theorems are stated on shared universal-algebraic and model-theoretic carriers (`FirstOrder.Language`, `FirstOrder.Language.Variety`, `FirstOrder.Language.Congruence`, `FirstOrder.Language.Derives`, `FirstOrder.Language.IsBasisFor`, `FirstOrder.Language.modelsFinEquations`, `FirstOrder.Language.classH`, `FirstOrder.Language.IsSubuniverse`, `FirstOrder.Language.IsMaltsevTermOn`, `FirstOrder.Language.IsCongruencePermutableClass`, `binLanguage`, `BoolXor`, `BoolAnd`) with zero custom axioms. All paper-specific declarations live strictly inside `namespace Papers.arxiv_2404_08843`.

## Module Map

| Module | Source Sections | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2404_08843.lean](Papers/arxiv_2404_08843/) | Root export | Exports all seven formalization modules |
| [Papers/arxiv_2404_08843/Defs.lean](Papers/arxiv_2404_08843/Defs.lean) | §2–§3 (Def. 2.1, Thm. 2.2, Cor. 2.3, Def. 3.9, Prop. 3.10) | `sigmaW`, `classH_maltsevProduct_eq_modelsFinEquations_sigmaW`, `isBasisFor_sigmaW_maltsevProduct`, `rhoZero`, `replicaCong_eq_transGen_rhoZero` |
| [Papers/arxiv_2404_08843/TermIdempotent.lean](Papers/arxiv_2404_08843/TermIdempotent.lean) | §3 (Lem. 3.1–Cor. 3.12) | `TermSubstLe`, `isTermIdempotent_of_termSubstLe`, `IsTermIdempotentVariety`, `csVariety`, `constAlgVariety`, `rsVariety`, `rbVariety`, `monounaryVariety`, `isTermIdempotentVariety_regularization`, `isIdempotent_of_isTermIdempotentVariety_of_isStronglyIrregular`, `isTermIdempotentVariety_iff_forall_equivClass_singleton`, `equivClass_isSubuniverse_or_singleton_of_mem_maltsevProduct`, `xxInvVariety_not_isTermIdempotentVariety` |
| [Papers/arxiv_2404_08843/MainTheorem.lean](Papers/arxiv_2404_08843/MainTheorem.lean) | §4 (Thm. 4.1, Steps A–G) | `replicaCong_iff_rhoZero_of_mem_classH`, `equivClass_satisfies_fin2_of_mem_classH`, `chainTerm`, `exists_chain_terms_realize_of_mem_classH`, `equivClass_models_of_mem_classH`, `maltsevProduct_isEquationalVariety_of_terms` |
| [Papers/arxiv_2404_08843/Corollaries.lean](Papers/arxiv_2404_08843/Corollaries.lean) | §2 & §5 (Thms. 2.4–2.6, Cors. 5.1, 5.2, 5.5, 5.7, Examples 5.3–5.8) | `maltsevProduct_isEquationalVariety_of_isIdempotent`, `maltsevProduct_isEquationalVariety_of_binary_terms`, `sreVariety_maltsevProduct_rsVariety_isEquationalVariety`, `stronglyIrregular_maltsevProduct_constAlgVariety_isEquationalVariety`, `stronglyIrregular_maltsevProduct_tauSemilattice_isEquationalVariety`, `IsIndependent`, `varietyJoin`, `lzVariety_maltsevProduct_rzVariety_isEquationalVariety`, `maltsevProduct_isEquationalVariety_of_isCongruencePermutable`, `maltsevProduct_isEquationalVariety_of_subvariety_permutable`, `grpExtVariety_maltsevProduct_latExtVariety_isEquationalVariety` |
| [Papers/arxiv_2404_08843/NonVarietyExample.lean](Papers/arxiv_2404_08843/NonVarietyExample.lean) | §5 (Example 5.9: `CS ∘ S ∉ Var`) | `csVariety_not_isRegular`, `csVariety_not_isStronglyIrregular`, `CSNotVarElem`, `CSQuotElem`, `not_classH_csVariety_maltsevProduct_tauSemilattice`, `not_isEquationalVariety_csVariety_maltsevProduct_tauSemilattice` |
| [Papers/arxiv_2404_08843/PurelyPolarized.lean](Papers/arxiv_2404_08843/PurelyPolarized.lean) | §6 (Prop. 6.1, Example 6.2, Cor. 6.3, Prop. 6.4) | `IsPolarTerm`, `IsPolarized`, `IsPurelyPolarized`, `IsPolarEquation`, `grpBinInvPolarVariety`, `rsVariety_not_isPolarized`, `IsPurelyPolarized.entails_iff_entails_polar`, `ckSemigroupVariety_not_isPurelyPolarized`, `ckMagmaVariety_isPurelyPolarized`, `IsZeroTerm`, `zerot_false_of_unused_var`, `IsZeroTerm.entails_subst_var`, `isZeroTerm_tfae_of_isPolarized` |
| [Papers/arxiv_2404_08843/PolarizedMaltsev.lean](Papers/arxiv_2404_08843/PolarizedMaltsev.lean) | §6 (Cor. 6.5, Prop. 6.6, Cors. 6.7–6.8, Lem. 6.9, Thm. 6.10, Cor. 6.11) | `IsPurelyPolarized.isZeroTerm_of_isPolarTerm`, `polarZeroBase`, `isPurelyPolarized_iff_exists_polarZeroBase`, `maltsevProduct_isEquationalVariety_of_isPurelyPolarized_of_polar_id`, `existsUnique_isSubuniverse_equivClass_of_isPurelyPolarized`, `mem_sup_replicaCong_iff`, `maltsevProduct_isEquationalVariety_of_isPurelyPolarized`, `maltsevProduct_constAlgVariety_isEquationalVariety` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2404_08843.Defs \
  Papers.arxiv_2404_08843.TermIdempotent \
  Papers.arxiv_2404_08843.MainTheorem \
  Papers.arxiv_2404_08843.NonVarietyExample \
  Papers.arxiv_2404_08843.PurelyPolarized \
  Papers.arxiv_2404_08843.Corollaries \
  Papers.arxiv_2404_08843.PolarizedMaltsev \
  Papers.arxiv_2404_08843
lake exe module-system Papers.arxiv_2404_08843
lake exe axioms --module Papers.arxiv_2404_08843
```

## Formalization Notes

All references below are to the compiled text of Tomasz Penza and Anna B. Romanowska, *"Mal'tsev products of varieties, II"* (`arXiv:2404.08843v1`, *Algebra Universalis* 83, Article no. 21, 2022, DOI `10.1007/s00012-022-00777-2`), in `Maltsev_II.tex` lines 1–814 (stopping at `\end{document}`). All counterexamples and repaired theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 6 Example 6.2 ($\mathcal{C}_k$, `Maltsev_II.tex:589–593`)

- **Source statement**: For $k \ge 2$, the semigroup variety $\mathcal{C}_k$ defined by the consequences of the identities $x_1 \cdots x_n = y_1 \cdots y_n$ ($n \ge k$) is claimed to be term idempotent and hence purely polarized (via the polar term $p(x) = x \cdots x$ of length $k$).
- **Statement discrepancy**: Because $\mathcal{C}_k$ is a variety of *semigroups*, it satisfies the nontrivial associativity identity $(x_0 \cdot x_1) \cdot x_2 = x_0 \cdot (x_1 \cdot x_2)$, whose sides each have length $3$. Whenever $k \ge 4$, associativity does not force length-$3$ terms to be term idempotents. Specifically, the $k$-element truncated-addition semigroup on $\{0, 1, \dots, k - 1\}$ with multiplication $i \star j = \min(i + j + 1, k - 1)$ satisfies associativity as well as all identities whose sides have length $\ge k$, yet $(0 \star 0) \star 0 = \min(2, k - 1)$ is not idempotent since $(2 \star 2) = \min(5, k - 1) \ne 2$ for $k \ge 4$. Hence $\mathcal{C}_k$ is neither term idempotent nor purely polarized for any $k \ge 4$.
- **Formal disproofs** (`PurelyPolarized.lean`):
  - `Papers.arxiv_2404_08843.ckSemigroupVariety_not_isTermIdempotentVariety`
  - `Papers.arxiv_2404_08843.ckSemigroupVariety_not_isPurelyPolarized`
- **Sharp repairs** (`PurelyPolarized.lean`):
  1. For semigroups with $k \in \{2, 3\}$, $\mathcal{C}_k$ is indeed purely polarized: `Papers.arxiv_2404_08843.ckSemigroupVariety_two_isPurelyPolarized` and `Papers.arxiv_2404_08843.ckSemigroupVariety_three_isPurelyPolarized` (via the syntactic characterization `ckSemigroupVariety_three_entails_iff` witnessed by the free 3-nilpotent semigroup `Nil3`).
  2. When associativity is omitted — i.e., for the binary magma (groupoid) variety `ckMagmaVariety k` axiomatized solely by identities whose sides both have variable-leaf length $\ge k$ — pure polarization holds for every $k \ge 2$: `Papers.arxiv_2404_08843.ckMagmaVariety_isPurelyPolarized` (via `ckMagmaVariety_entails_iff`).

---

### 2. Section 6 Zero-Term Substitution Identity (Equation (6.2), `Maltsev_II.tex:612–615`)

- **Source statement**: For a zero term $p(x)$ of a variety $\mathcal{V}$, any term $t(x_1, \dots, x_n)$, and every $1 \le i \le n$, equation (6.2) states that
  $$\mathcal{V} \models t(x_1, \dots, x_{i-1}, p(x), x_{i+1}, \dots, x_n) = p(x).$$
- **Statement discrepancy**: In Section 1 (`Maltsev_II.tex:110`), the paper notes that a term $t(x_1, \dots, x_n)$ need not actually involve every variable $x_1, \dots, x_n$. If the variable $x_i$ does not occur in $t$, substituting $p(x)$ for $x_i$ leaves $t$ unchanged, and $t$ need not be equivalent to $p(x)$ in $\mathcal{V}$. For example, in the variety $\mathcal{CS}$ of constant semigroups (`csVariety`), $p(x_0) = x_0 \cdot x_0$ is a zero term, whereas for $t(x_0, x_1) = x_0$ and $i = 1$, substituting $p(x_2)$ for $x_1$ yields $x_0$, which is not equivalent to $x_2 \cdot x_2$ in $\mathcal{CS}$.
- **Formal disproof** (`PurelyPolarized.lean`):
  - `Papers.arxiv_2404_08843.zerot_false_of_unused_var`
- **Sharp repair** (`PurelyPolarized.lean`):
  - Assuming the variable $x_i$ actually occurs in $t$ (`i ∈ t.varSet`), the identity holds in full generality: `Papers.arxiv_2404_08843.IsZeroTerm.entails_subst_var`. All downstream results in Section 6 (Proposition 6.4 and subsequent theorems) apply the substitution only to operation symbols $\omega(x_1, \dots, x_n)$ where every coordinate $x_i$ appears, and therefore hold as stated.
