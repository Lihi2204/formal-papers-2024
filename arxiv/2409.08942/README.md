# Topics, Non-Uniform Substitutions, and Variable Sharing (`arXiv:2409.08942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor repairable discrepancies encountered while formalizing Shawn Standefer,
Shay Allen Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable
Sharing* (`arXiv:2409.08942v1`, `main.tex`). In every case, the
literal wording is shown not to hold as stated by a formal counterexample under standard Lean axioms, an adjusted formulation
is proved, and all downstream theorems hold without modification.

1. **Implication guard in lericone assignments (§4.1, `main.tex:475-480`)**
   - *Source statement*: The conditional evaluation clause for $f(\overline{x}, A \to B)$ splits
     on whether $\overline{x}$ is $c$-free (moving to $\overline{x}c$) versus contains $c$ (moving
     to $l\overline{x}$ and $r\overline{x}$).
   - *Counterexample*: Under the literal $c$-free guard (`LericoneAssign.evalCFreeVariant`),
     $f(\varepsilon, \neg\neg(p_0 \to p_0)) = 1$ for every assignment $f$
     (`Papers.arxiv_2409_08942.evalCFreeVariant_neg_neg_imp_self_eq_true`), whereas
     $\neg\neg(p_0 \to p_0) \notin \mathbf{CL}^{\mathsf{LRCN}}$
     (`Papers.arxiv_2409_08942.not_mem_lrcnClosure_classicalLogic_neg_neg_imp_self`), contradicting
     Theorem 3 ($\mathbf{CL}^{\mathsf{LRCN}} = \mathbf{CLV}$) and the parse-tree labeling of
     Section 3 where $c$ is introduced only at the root $\overline{x} = \varepsilon$.
   - *Repair*: Branch on $\overline{x} = \varepsilon$ (moving to $c$) versus $\overline{x} \neq
     \varepsilon$ (moving to $l\overline{x}$ and $r\overline{x}$), matching `Lrn.cTransform`,
     Section 5.1 tableau rules, and Theorem 3 (`LericoneAssign.eval`,
     `lrcnClosure_classicalLogic_eq_clvLogic`).

2. **Incompatibility of literal atomic injectivity and faithfulness (§4.4, Def. 22, `main.tex:888-890`)**
   - *Source statement*: Definition 22 defines a faithful skeleton using an atomic injective
     substitution that is simultaneously faithful.
   - *Counterexample*: Over any `[Nonempty α]`, no lericone substitution can be both
     `IsAtomicInjective` and `IsFaithful`, since faithfulness forces $\sigma(\varepsilon, a) =
     \sigma(nn, a)$ while $\varepsilon \neq nn$
     (`Papers.arxiv_2409_08942.not_isAtomicInjective_and_isFaithful`).
   - *Repair*: Require injectivity modulo canonical faithful normalization $\tilde{t}$
     (`LericoneSubst.IsAtomicFaithfulInjective`), realized polymorphically by `univFaithfulSubst`
     (`univFaithfulSubst_isAtomicFaithfulInjective`) and on $\mathbb{N}$ by `faithfulGodelSubst`
     (`faithfulGodelSubst_isAtomicFaithfulInjective`), preserving Theorems 6–7 and faithful
     compactness.

3. **Atomic faithfulness does not imply full faithfulness (§4.4, Def. 21 & Lemma 19, `main.tex:869-878`; §5.2, Lemma 28, `main.tex:1152-1164`)**
   - *Source statement*: Lemma 19 and Lemma 28 state that if $f(\overline{x}, p) = f(\overline{y}, p)$
     for all atoms $p$ whenever $\overline{x} \sim \overline{y}$, then $f(\overline{x}, A) =
     f(\overline{y}, A)$ for all formulas $A$.
   - *Counterexample*: Setting $f(\overline{z}, p) = 1 \iff \rho(\overline{z}) = l\varepsilon$
     gives an atomically faithful assignment with $f(\varepsilon, a \to a) = 1$ but
     $f(nn, a \to a) = 0$ because $\rho(l(nn)) = l\varepsilon \neq r\varepsilon = \rho(r(nn))$
     while $f(\varepsilon, a \to a)$ evaluates both antecedent and consequent at $c$
     (`Papers.arxiv_2409_08942.exists_isAtomicallyFaithful_not_isFaithful`).
   - *Repair*: Define faithful assignments by invariance under $\sim$ for all formulas
     (`LericoneAssign.IsFaithful`). While full faithfulness is strictly weaker than atomic
     invariance under $\tilde{t}$ (`LericoneAssign.exists_isFaithful_ne_faithfulNorm`), the two
     classes yield the exact same faithful lericone consequence relation
     (`faithfulLericoneEntails_iff_eq_faithfulNorm`), under which Theorems 6–7, Corollaries 4
     and 7, and Theorems 10–11 hold.

4. **Unnormalized separation assignment in Lemma 23 (§4.4, `main.tex:914-926`)**
   - *Source statement*: Lemma 23 defines $h^\sim(\overline{x}, p)$ using $f^+_A(\overline{x}, p)$
     whenever $\overline{x} \sim \mathsf{lrcn}((A \to B)[p])$, where $f^+_A$ checks strict equality
     against $\mathsf{lrcn}(A[p])$.
   - *Counterexample*: For $A = p$ and $B = q$, $\overline{x} = c$ matches $c$ while
     $\overline{x} = nnc \sim c$ does not, so the literal assignment `literalFaithfulSepAssign`
     fails even atomic faithfulness
     (`Papers.arxiv_2409_08942.not_isAtomicallyFaithful_literalFaithfulSepAssign`,
     `Papers.arxiv_2409_08942.exists_disjoint_not_isFaithful_literalFaithfulSepAssign`).
   - *Repair*: Normalize via `LericoneAssign.faithfulNormalize` (`faithfulSepAssign`), which is
     faithful (`isFaithful_faithfulSepAssign`) and separates $A \to B$ whenever $A$ and $B$ share
     no atoms (`faithfulSepAssign_eval_impLeft`, `faithfulSepAssign_eval_impRight`), proving
     Theorem 7 (`hasVariableSharing_clvSimLogic`), Corollary 7, and Corollary 4.

5. **Sign typo in the Negative Disjunction tableau diagram (§5.1, `main.tex:972-976`)**
   - *Source statement*: The displayed Negative Disjunction rule diagram writes the conclusions as
     $\langle \overline{x}, 1, A \rangle$ and $\langle \overline{x}, 1, B \rangle$ instead of sign $0$.
   - *Counterexample*: Conformity is not preserved by the literal diagram on $A = B = a$ with
     $f(\varepsilon, a) = 0$ (`Papers.arxiv_2409_08942.exists_literalNegOrDiagram_counterexample`).
   - *Repair*: Use sign $0$ in both conclusions (matching Definition 25's table and Theorem 8).

6. **Omitted `n` prefix in Definition 25 Negation table rows (§5.1, `main.tex:1029-1030`)**
   - *Source statement*: The Negation rows of Definition 25 list $\langle \overline{x}, 0, A \rangle$
     and $\langle \overline{x}, 1, A \rangle$ without prepending $n$ to $\overline{x}$.
   - *Counterexample*: Conformity is not preserved by the literal table row on $\neg a$ with
     $f(\varepsilon, a) = f(n, a) = 0$
     (`Papers.arxiv_2409_08942.exists_literalDef25Neg_counterexample`).
   - *Repair*: Prepend $n$ to $\overline{x}$ (matching the Negation diagrams in `main.tex:986-995`
     and Lemma 24).

7. **Non-equivalence of $\vdash^\sim$ and $\vdash^\sim_2$ in Lemma 26 (§5.2, `main.tex:1118-1126`)**
   - *Source statement*: Lemma 26 asserts $X \vdash^\sim A \iff X \vdash^\sim_2 A$, where
     $\vdash^\sim_2$ omits the Faithfulness Rule and closes branches on opposite-signed formulas at
     $\sim$-equivalent sequences.
   - *Counterexample*: For $X = \emptyset$ and $A = \neg\neg(a \to a)$, we have
     $\emptyset \vdash^\sim A$ (reducing $nn$ to $\varepsilon$ before applying the $\varepsilon$-implication
     rule), whereas $\emptyset \nvdash^\sim_2 A$ because without the Faithfulness Rule the implication
     expands at $nn \neq \varepsilon$ into $l(nn)$ and $r(nn)$, which are not $\sim$-equivalent
     (`Papers.arxiv_2409_08942.exists_tableauProvesFaithful_not_tableauProvesFaithful2`).
   - *Repair*: Closing branches modulo $\tilde{t}$-equality (`TableauProvesFaithfulNorm2`) restores
     exact equivalence with $\vdash^\sim$ and $\vDash_{\mathsf{LRCN}^\sim}$
     (`Papers.arxiv_2409_08942.tableauProvesFaithful_iff_tableauProvesFaithfulNorm2`,
     `Papers.arxiv_2409_08942.tableauProvesFaithfulNorm2_iff_faithfulLericoneEntails`).

8. **Faithful countermodel extension from atomic faithfulness on $\mathsf{At}(X)$ in Lemma 29 (§5.2, `main.tex:1166-1183`)**
   - *Source statement*: Lemma 29 claims that if $f$ is atomically faithful on $\mathsf{At}(X)$,
     then $f$ can be modified to a faithful assignment $f'$ agreeing with $f$ on every $B \in X$
     at $\varepsilon$.
   - *Counterexample*: For $X = \{\neg\neg(a \to a)\}$ and $f(\overline{z}, p) = 1 \iff
     \rho(\overline{z}) = l\varepsilon$, $f$ is globally atomically faithful with
     $f(\varepsilon, \neg\neg(a \to a)) = 0$, whereas every faithful assignment satisfies
     $f'(\varepsilon, \neg\neg(a \to a)) = 1$
     (`Papers.arxiv_2409_08942.exists_findFaithfulCounterexample_counterexample`).
   - *Repair*: Requiring consistency of $f$ modulo $\tilde{t}$ on $\mathsf{At}(X)$ guarantees a
     faithful assignment $f'$ agreeing with $f$ on all $B \in X$ at $\varepsilon$
     (`Papers.arxiv_2409_08942.exists_isFaithful_eval_eq_of_faithfulNorm_consistent`).

## Source & Attribution

- **Title**: *Topics, Non-Uniform Substitutions, and Variable Sharing*
- **Author(s)**: Shawn Standefer, Shay Allen Logan, Thomas Macaulay Ferguson
- **Copyright**: Copyright © 2025 Shawn Standefer, Shay Allen Logan, Thomas Macaulay Ferguson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08942 (`arXiv:2409.08942v1`); DOI: https://doi.org/10.1017/s1755020325100725; *The Review of Symbolic Logic*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples
from Sections 2–5 of `arXiv:2409.08942v1` (`main.tex`; Section 1
is the Introduction and Section 6 is the Conclusion).
All declarations in `Papers/arxiv_2409_08942/` reside inside `namespace Papers.arxiv_2409_08942`,
build on the reusable relevant-logic syntax and Hilbert-system modules in
`PaperLib.Logic.NonClassical.RelevantLogic.{Syntax,Hilbert}`, and are proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
additional axioms.

Several minor repairable discrepancies in `arXiv:2409.08942v1` (literal edge-case conditions in
Sections 4.1, 4.4, 5.1, and 5.2) are documented in `## Formalization Notes` together with
formal counterexamples to the literal wording and verified proofs of the amended statements and
all downstream theorems.

## Module Map

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| [`Papers/arxiv_2409_08942.lean`](Papers/arxiv_2409_08942/) | All | Umbrella re-exporting all eleven modules |
| [`Defs.lean`](Papers/arxiv_2409_08942/Defs.lean) | §3 (Defs 1 & 4, Lemma 1) | `Lrn`, `LericoneSeq`, `Lrn.cTransform`, canonical embeddings `toLericoneSeq`/`snocC` |
| [`ParseTrees.lean`](Papers/arxiv_2409_08942/ParseTrees.lean) | §3 (Defs 2–3, Exs 1–3) | Partial and maximal lericone parse trees (`LericoneParseTree`, `lpt`, `lrn`, `lrcn`), worked examples |
| [`Substitutions.lean`](Papers/arxiv_2409_08942/Substitutions.lean) | §3 (Defs 5–9, Ex 4, Lemmas 2–3, Cors 1–2) | `LericoneSubst`, transforms `t(σ)`, shifts `σ^y`, atomic injectivity, Gödel coding |
| [`FaithfulLericones.lean`](Papers/arxiv_2409_08942/FaithfulLericones.lean) | §3.1 (Def 10), §4.2 (Def 17), §4.4 (Lemma 22), §5.2 (Def 28, Lemma 25) | `FaithfulEquiv` ($\sim$), `Polarity`, double-negation reduct `faithfulReduct` ($\rho$), polarity invariance |
| [`FaithfulSubstitutions.lean`](Papers/arxiv_2409_08942/FaithfulSubstitutions.lean) | §3.1 & §4.4 | Canonical `faithfulNorm`, faithful lericone substitutions, faithful shifts, injectivity modulo $\tilde{t}$ |
| [`HilbertInvariance.lean`](Papers/arxiv_2409_08942/HilbertInvariance.lean) | §3–3.1 (Thms 1–2), §4.1 | Invariance of $\mathbf{BM}$ and $\mathbf{B}$ under lericone/faithful substitutions; `LericoneAssign` and `eval` |
| [`CLV.lean`](Papers/arxiv_2409_08942/CLV.lean) | §4.1 & §4.3 (Defs 11–16, Lemmas 4–10 & 14–16, Cor 6, Thms 3 & 5) | $\mathbf{CLV}$, `lrcnClosure_classicalLogic_eq_clvLogic`, skeletons, compactness of $\vDash_{\mathsf{LRCN}}$ |
| [`VariableSharing.lean`](Papers/arxiv_2409_08942/VariableSharing.lean) | §3.2, §4.2 (Def 18, Lemmas 11–13, Thm 4, Cors 3 & 5) | Strict separation $\mathbf{BM} \subsetneq \mathbf{CLV}$, `posAssign`/`negAssign`/`sepAssign`, variable sharing for $\mathbf{CLV}$ and $\mathbf{BM}$ |
| [`FaithfulCLV.lean`](Papers/arxiv_2409_08942/FaithfulCLV.lean) | §4.4 (Defs 19–22, Lemmas 17–21 & 23, Thms 6–7, Cors 4 & 7) | $\mathbf{CLV}^\sim$, `faithfulLrcnClosure_classicalLogic_eq_clvSimLogic`, faithful variable sharing, $\mathbf{B} \subsetneq \mathbf{CLV}^\sim$, compactness |
| [`Tableaux.lean`](Papers/arxiv_2409_08942/Tableaux.lean) | §5.1 (Defs 23–27, Lemma 24, Thms 8–9) | Tableau calculus $\vdash$, soundness, saturation, Zorn open-branch construction, completeness |
| [`FaithfulTableaux.lean`](Papers/arxiv_2409_08942/FaithfulTableaux.lean) | §5.2 (Defs 29–30, Lemmas 26–30, Thms 10–11) | Faithful tableau calculus $\vdash^\sim$, normalized calculus $\vdash^\sim_{\mathrm{norm}}$, soundness, completeness |
