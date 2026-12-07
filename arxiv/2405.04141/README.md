# Element Orders in Extraspecial Groups (`arXiv:2405.04141`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical issues identified in the compiled LaTeX source
`main.tex` (`arXiv:2405.04141`, Mihai-Silviu Lazorec, *Element orders
in extraspecial groups*) and how they are resolved in the formalization.

### 1. Missing Pairwise-Coprime Order Hypothesis in `Lemma 3.1 (vi)` (`main.tex` lines 288, 297)

- **Source statement**: `Lemma 3.1 (vi)` (`main.tex` lines 288, 297) asserts that for finite groups
  $G_1, G_2, \ldots, G_l$ ($l \ge 2$),
  $$\mathrm{cdeg}(G_1 \times G_2 \times \cdots \times G_l) = \prod_{i=1}^l \mathrm{cdeg}(G_i).$$
- **Mathematical issue**: Multiplicativity of the cyclicity degree $\mathrm{cdeg}(G) = |C(G)|/|L(G)|$
  requires the subgroup lattice $L(G_1 \times \cdots \times G_l)$ and cyclic subgroup poset
  $C(G_1 \times \cdots \times G_l)$ to decompose as direct products of $L(G_i)$ and $C(G_i)$,
  which holds if and only if $\gcd(|G_i|, |G_j|) = 1$ for all $i \neq j$. Without pairwise
  coprime group orders, the formula is false.
- **Explicit counterexample**: Take $l = 2$ and $G_1 = G_2 = C_2$ (`Multiplicative (ZMod 2)`).
  Then $|C(C_2)| = 2$ and $|L(C_2)| = 2$, so $\mathrm{cdeg}(C_2) = 1$, whereas $C_2 \times C_2$
  has $4$ cyclic subgroups (trivial and three order-$2$ subgroups) and $5$ subgroups in total,
  giving
  $$\mathrm{cdeg}(C_2 \times C_2) = \frac{4}{5} \neq 1 = \mathrm{cdeg}(C_2) \cdot \mathrm{cdeg}(C_2).$$
- **Formalization resolution (`CyclicityDensity.lean`)**:
  - `lemma_3_1_vi_repaired` formalizes the repaired multiplicativity theorem under the exact
    hypothesis `hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))` (which
    is satisfied in all downstream applications of `Lemma 3.1 (vi)` in `Theorem 3.2` and
    `Corollary 3.3`, where the direct factors have prime-power orders for distinct primes).
  - `lemma_3_1_vi_counterexample_fin_two` formally verifies on `Fin 2 → Multiplicative (ZMod 2)`
    that `Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) = 4 / 5`,
    `(∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2))) = 1`, and
    `Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) ≠ ∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2))`,
    and `lemma_3_1_vi_counterexample` packages this into an existential disproof.

## Source & Attribution

- **Title**: *Element orders in extraspecial groups*
- **Author(s)**: Mihai-Silviu Lazorec
- **Copyright**: Copyright © 2024 Mihai-Silviu Lazorec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04141 (`arXiv:2405.04141v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

This formalization covers all compiled definitions, remarks, examples, lemmas, propositions,
theorems, and corollaries of `main.tex` (`arXiv:2405.04141`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalization note repaired (`Lemma 3.1 (vi)`)**: In `main.tex` (lines 288, 297), `Lemma 3.1 (vi)`
  states $\mathrm{cdeg}(G_1 \times \cdots \times G_l) = \prod_{i=1}^l \mathrm{cdeg}(G_i)$ for
  arbitrary finite groups $G_1, \dots, G_l$. As stated without a coprimality hypothesis, this
  identity fails whenever $\gcd(|G_i|, |G_j|) > 1$ (for instance, for $C_2 \times C_2$ we have
  $\mathrm{cdeg}(C_2 \times C_2) = 4/5 \neq 1 = \mathrm{cdeg}(C_2)^2$). We formalize the
  amended statement `lemma_3_1_vi_repaired` assuming pairwise coprime group orders
  `Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))` (which is the exact case
  used in `Theorem 3.2` and `Corollary 3.3`), together with the explicit counterexamples
  `lemma_3_1_vi_counterexample_fin_two` on `Fin 2 → Multiplicative (ZMod 2)` (`4 / 5 ≠ 1`) and
  `lemma_3_1_vi_counterexample`. See `## Formalization Notes` for full details.

## Module Architecture

All declarations are isolated inside `namespace Papers.arxiv_2405_04141`:

| Module | Paper Coverage (`main.tex`) |
|:--- |:--- |
| `Defs.lean` | Section 1 definitions (`IsAlmostExtraspecialPGroup` and `IsGeneralizedExtraspecialPGroup`, extending `IsSpecialPGroup` and `IsExtraspecialPGroup` from `PaperLib`; `sumElementOrders` $\psi(G)$, `exactOrderCount` $n_d(G)$, `cyclicityDegree` $\mathrm{cdeg}(G)$, $\Omega_{\{i\}}(G)$, $\Omega_i(G)$) and prime-exponent order formulas. |
| `CyclicityDensity.lean` | Section 3 `Lemma 3.1 (i)–(vi)` (including repaired pairwise-coprime `lemma_3_1_vi_repaired` and explicit `Fin 2 → Multiplicative (ZMod 2)` counterexample `lemma_3_1_vi_counterexample_fin_two`), `Theorem 3.2` ($\overline{\{\mathrm{cdeg}(G) \mid G \in \mathcal{M}\}} = [0,1]$ whenever $\mathcal{M}$ contains all nonempty finite direct products of distinct odd-prime groups $M_{p^3}$, answering `Question 1.1`), and `Corollary 3.3 (i)–(ii)` (extension to any superclass $\mathcal{C} \supseteq \mathcal{M}$ and approximation of every $a \in [0,1]$ by a sequence of finite direct products of distinct odd-prime groups $M_{p^3}$). |
| `CentralProductBasic.lean` | Universal lifting (`centralProductLiftHom`), symmetry/associativity/automorphism invariance of central products, and center-automorphism extensions for $He_p$. |
| `IteratedCentralProducts.lean` | Iterated central-product families $D_8^{\circ n}$, $D_8^{\circ (n-1)} \circ Q_8$, $D_8^{\circ n} \circ C_4$, $He_p^{\circ n}$, $M_{p^3}^{\circ n}$, $He_p^{\circ n} \circ C_{p^2}$ and cocycle model isomorphisms. |
| `TwoGroupFactorExchange.lean` | Section 2 2-group factor-exchange isomorphisms $D_8 \circ C_4 \simeq_* Q_8 \circ C_4$, $D_8^{\circ n} \circ C_4 \simeq_* (D_8^{\circ (n-1)} \circ Q_8) \circ C_4$, and $Q_8 \circ Q_8 \simeq_* D_8 \circ D_8$. |
| `OddHeisenbergFactorExchange.lean` | Section 2 odd-prime base factor-exchange isomorphism $He_p \circ C_{p^2} \simeq_* M_{p^3} \circ C_{p^2}$. |
| `OddIteratedFactorExchange.lean` | Section 2 odd-prime iterated factor-exchange isomorphism $He_p^{\circ n} \circ C_{p^2} \simeq_* M_{p^3}^{\circ n} \circ C_{p^2}$. |
| `ModularFactorExchange.lean` | Odd-prime central-product equivalence $M_{p^3} \circ M_{p^3} \simeq_* M_{p^3} \circ He_p$. |
| `ExtraspecialClassification.lean` | Section 2 `Lemma 2.1 (i)` (classification of finite extraspecial $p$-groups for $p = 2$ and odd $p$). |
| `TwoGroupOrders.lean` | Section 2 `Lemma 2.4`, inductive relation `(1)`, `Theorem 2.5 (i)–(vi)` ($n_2, n_4, \psi$ for all six 2-group families), and Section 2 remark $|\Omega_{\{1\}}(D_8 \circ C_4)| = 8$ vs $|\Omega_1(D_8 \circ C_4)| = 16$. |
| `OddGroupOrders.lean` | Section 2 regularity & powerfulness remarks (`main.tex` line 214) and `Theorem 2.7 (i)–(vi)` ($n_p, n_{p^2}, \psi$ for all six odd-prime families). |
| `GeneralizedClassification.lean` | Section 2 `Lemma 2.1 (ii)–(iii)` and `Lemma 2.2 (i)–(ii)` (classification and exponent dichotomy for almost and generalized extraspecial $p$-groups). |
| `Examples.lean` | Section 2 `Example 2.8` (all 12 table entries for $|G| \in \{p^3, p^4\}$, equal-$\psi$ collisions for odd $p$ and $p = 2$, and non-isomorphism witnesses). |
