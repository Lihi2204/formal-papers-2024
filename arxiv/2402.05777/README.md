# Formalization of `arxiv-2402.05777`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of *Groups of permutations preserving orientation (parity) of subsets of a fixed
size, and related monoids* by Vítor Fernandes and Alexei Vernitski (`arXiv:2402.05777v2`).

## Formalization Notes

Reference source: Vítor Fernandes and Alexei Vernitski, *Groups of permutations preserving
orientation (parity) of subsets of a fixed size, and related monoids*, `arXiv:2402.05777v2`
(`VF-and-AV-2024.tex`).

### 1. Boundary Condition in Lemma (`ginclusion`) (`VF-and-AV-2024.tex:456-459`)

### Note

In Section 8 (`VF-and-AV-2024.tex:456-459`), Lemma (`ginclusion`) states:

> Let $p, q \in \{2, \ldots, n\}$. We have $\Gamma_n^p \subseteq \Gamma_n^q$ if and only if
> $p = 2 \pmod 4$ or $q = 1 \pmod 4$ or $p = q \pmod 4$.

The converse direction fails when $p \in \{n - 1, n\}$ and $q < p$, because $\Gamma_n^{n-1}$ and
$\Gamma_n^n = A_n$ are strictly larger than every $\Gamma_n^q$ with $2 \le q \le n - 2$ (and
$|A_n| > |\Gamma_n^{n-1}|$), so $\Gamma_n^p \not\subseteq \Gamma_n^q$ whenever $p \in \{n-1, n\}$
and $q < p$, even if $p \equiv 2 \pmod 4$, $q \equiv 1 \pmod 4$, or $p \equiv q \pmod 4$.

For instance, at $(n, p, q) = (6, 6, 2)$ all standing hypotheses $0 < n$ and $2 \le p, q \le n$
hold and $p \equiv 2 \pmod 4$, yet $|\Gamma_6^6| = |A_6| = 360 > 1 = |\Gamma_6^2|$, so
$\Gamma_6^6 \not\subseteq \Gamma_6^2$.

### Formalized counterexample and adjusted formulations

All theorems below are proved under standard Lean axioms in
`Papers/arxiv_2402_05777/GroupInclusions.lean`:

- **Counterexample**:
  `Papers.arxiv_2402_05777.not_gammaGroup_six_six_le_two` establishes
  $\Gamma_6^6 \not\subseteq \Gamma_6^2$, and
  `Papers.arxiv_2402_05777.disproof_literal_ginclusion` refutes the unrestricted biconditional
  for all $n > 0$ and $2 \le p, q \le n$.
- **Exact unrestricted characterization**:
  `Papers.arxiv_2402_05777.gammaGroup_le_gammaGroup_iff` proves that for all $2 \le p, q \le n$,
  $$\Gamma_n^p \subseteq \Gamma_n^q \iff (p \le q \lor p \le n - 2) \land
    (p \equiv 2 \pmod 4 \lor q \equiv 1 \pmod 4 \lor p \equiv q \pmod 4).$$
- **Restricted characterization under $p \le q$**:
  `Papers.arxiv_2402_05777.gammaGroup_le_gammaGroup_iff_of_le` proves that for all
  $2 \le p \le q \le n$,
  $$\Gamma_n^p \subseteq \Gamma_n^q \iff
    p \equiv 2 \pmod 4 \lor q \equiv 1 \pmod 4 \lor p \equiv q \pmod 4.$$

### Downstream impact

Every downstream application of Lemma (`ginclusion`) in Section 8 — namely Lemma (`inclusion`),
Lemma (`converse`), and Theorem (`relations`) — operates in the regime $p \le q$ (supplied by
Lemma (`winclusion`) in Lemma (`inclusion`) and assumed explicitly in Lemma (`converse`)). All
downstream statements in Sections 8 and 9 therefore hold verbatim and are proved in full in
`Papers/arxiv_2402_05777/MonoidInclusions.lean` and `Papers/arxiv_2402_05777/DeltaMonoids.lean`.

## Source & Attribution

- **Title**: *Groups of permutations preserving orientation (parity) of subsets of a fixed size, and related monoids*
- **Author(s)**: Vitor Fernandes, Alexei Vernitski
- **Copyright**: Copyright © 2024 Vitor Fernandes, Alexei Vernitski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05777 (`arXiv:2402.05777v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, table entry, Hasse diagram covering relation, and
separating counterexample in the compiled source `VF-and-AV-2024.tex`
(Sections 1–9) is formalized under standard Lean axioms, with no extra axioms.

One local statement discrepancy in Section 8 — Lemma (`ginclusion`) omits the side condition
$p \le q \lor p \le n - 2$ when $p \in \{n - 1, n\}$ and $q < p$ — is recorded with a formal
counterexample at $(n, p, q) = (6, 6, 2)$ and sharp repaired equivalences in
`## Formalization Notes`. All downstream results in Sections 8 and 9 hold verbatim.

## Module Map

All declarations live in `namespace Papers.arxiv_2402_05777` and are re-exported by
`Papers/arxiv_2402_05777.lean`.

| Module | Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_05777/Defs.lean` | §1 | Canonical permutations $\iota_n, \sigma_n, \rho_n$, subgroups $Z_n, \{\iota_n, \rho_n\}, D_n$, and monotone partial mappings |
| `Papers/arxiv_2402_05777/CyclicSeq.lean` | §1 | Cyclic, anti-cyclic, and oriented sequences; sorted-rotation and uniqueness characterizations |
| `Papers/arxiv_2402_05777/Oriented.lean` | §1, §6 | Oriented partial mappings and classical transformation monoids $O_n, M_n, OP_n, OR_n$ |
| `Papers/arxiv_2402_05777/Inversions.lean` | §2 | Inversions and parity of injective partial mappings, Lemma `lem:product-is-even`, $\Gamma_n^t$, and $\Gamma_n^1, \Gamma_n^2, \Gamma_n^n$ |
| `Papers/arxiv_2402_05777/DihedralGroups.lean` | §3 | Cyclic betweenness, Lemmas `lem:between`, `lem:in-D`, `lem:sigma-in-Gamma`, `lem:rho-in-Gamma`, and Theorem `2ton-2` |
| `Papers/arxiv_2402_05777/ParityAlternating.lean` | §4 | $PAP_n$ and its cardinality, Lemmas `lem:in-PAP-all-equal` and `lem:Gamma-in-PAP`, Theorem $\|\Gamma_n^{n-1}\| = \frac{1}{2}\|PAP_n\|$, and Proposition `grnew` |
| `Papers/arxiv_2402_05777/GroupInclusions.lean` | §2, §8 | $\Gamma_n^3 = Z_n$, $\|\Gamma_{11}^t\|$ cardinality table, generator membership in $A_n$ and $\Gamma_n^{n-1}$, counterexample and adjusted formulations for Lemma `ginclusion` |
| `Papers/arxiv_2402_05777/ClassicalMonoids.lean` | §5–§7 | Rank slices, $\Sigma_n^t$, Propositions `prop:monoids-easy-observations`, `t=2`, `prop:generators-of-monoids`, `w4`, and Theorem `transversals` |
| `Papers/arxiv_2402_05777/MonoidInclusions.lean` | §6, §8 | Propositions `prop:embedding-of-classical-monoids` and `t=3`, counterexamples at $t = 3, 4, 5$, Lemmas `winclusion`, `inclusion`, `converse`, Theorem `relations`, and Hasse covering relation |
| `Papers/arxiv_2402_05777/DeltaMonoids.lean` | §9 | Alternative monoids $\Delta_n^t$, unit groups $\Gamma_n^t$, $\Delta_n^1, \Delta_n^n$, Theorem `2ton-2mon`, and $t = n - 2$ boundary cases ($n = 4, 5$ and $n \ge 6$ counterexample) |

## Main Theorem Correspondence

- **Lemma (`lem:product-is-even`)** (`VF-and-AV-2024.tex:88-90`): `Papers.arxiv_2402_05777.isEvenPartial_comp`
- **Table of $|\Gamma_{11}^t|$** (`VF-and-AV-2024.tex:104-113`): `Papers.arxiv_2402_05777.card_gammaGroup_eleven_table`
- **Lemma (`lem:between`)** (`VF-and-AV-2024.tex:133-135`): `Papers.arxiv_2402_05777.card_inversions_insert_mod_two`
- **Lemma (`lem:in-D`)** (`VF-and-AV-2024.tex:137-139`): `Papers.arxiv_2402_05777.gammaGroup_le_dihedralPermGroup`
- **Lemma (`lem:sigma-in-Gamma`)** (`VF-and-AV-2024.tex:147-149`): `Papers.arxiv_2402_05777.sigmaPerm_mem_gammaGroup_iff_of_le_sub_two` (and generalized `sigmaPerm_mem_gammaGroup_iff`)
- **Lemma (`lem:rho-in-Gamma`)** (`VF-and-AV-2024.tex:158-160`): `Papers.arxiv_2402_05777.rhoPerm_mem_gammaGroup_iff`
- **Theorem (`2ton-2`)** (`VF-and-AV-2024.tex:166-174`): `Papers.arxiv_2402_05777.gammaGroup_classify_two_to_sub_two`
- **Lemma (`lem:in-PAP-all-equal`)** (`VF-and-AV-2024.tex:182-185`): `Papers.arxiv_2402_05777.card_inversions_erase_mod_two_eq_of_mem_pap`
- **Lemma (`lem:Gamma-in-PAP`)** (`VF-and-AV-2024.tex:195-197`): `Papers.arxiv_2402_05777.disjoint_gammaGroup_sub_one_negGammaSubOne`, `Papers.arxiv_2402_05777.parityAlternatingGroup_eq_union`
- **Theorem ($|\Gamma_n^{n-1}| = \frac{1}{2}|PAP_n|$)** (`VF-and-AV-2024.tex:208-210`): `Papers.arxiv_2402_05777.two_mul_card_gammaGroup_sub_one`
- **Proposition (`grnew`)** (`VF-and-AV-2024.tex:224-226`): `Papers.arxiv_2402_05777.gammaGroup_sub_one_eq_inf_of_odd`
- **Proposition (`prop:monoids-easy-observations`)** (`VF-and-AV-2024.tex:269-274`): `Papers.arxiv_2402_05777.sigmaMonoid_one`, `sigmaMonoid_self`, `unitsSigmaMonoidMulEquiv`, `sigmaMonoid_rankLe`
- **Proposition (`t=2`)** (`VF-and-AV-2024.tex:283-285`): `Papers.arxiv_2402_05777.sigmaMonoid_two`
- **Proposition (`prop:generators-of-monoids`)** (`VF-and-AV-2024.tex:291-293`): `Papers.arxiv_2402_05777.orderPreservingMonoid_eq_closure_rank_sub_one`, `monotoneMonoid_eq_closure`, `orientationPreservingMonoid_eq_closure`, `orientedMonoid_eq_closure`, and `*_eq_closure_rankGe`
- **Proposition (`prop:embedding-of-classical-monoids`)** (`VF-and-AV-2024.tex:296-303`): `Papers.arxiv_2402_05777.orderPreservingMonoid_le_sigmaMonoid`, `orientationPreservingMonoid_le_sigmaMonoid_of_odd`, `orientationPreservingMonoid_le_sigmaMonoid_of_mod_four_eq_three`, `monotoneMonoid_le_sigmaMonoid_of_mod_four_eq_zero`, `orientedMonoid_le_sigmaMonoid_of_mod_four_eq_one`, `prop_embedding_of_classical_monoids`
- **Proposition (`t=3`)** (`VF-and-AV-2024.tex:309-311`): `Papers.arxiv_2402_05777.sigmaMonoid_three`
- **Proposition (`w4`)** (`VF-and-AV-2024.tex:364-367`): `Papers.arxiv_2402_05777.mem_orientedMonoid_iff_forall_inj_width_four`
- **Theorem (`transversals`)** (`VF-and-AV-2024.tex:413-419`): `Papers.arxiv_2402_05777.transversals`
- **Lemma (`winclusion`)** (`VF-and-AV-2024.tex:428-430`): `Papers.arxiv_2402_05777.le_of_sigmaMonoid_le`
- **Lemma (`ginclusion`)** (`VF-and-AV-2024.tex:456-459`): `Papers.arxiv_2402_05777.disproof_literal_ginclusion` (counterexample at `(6, 6, 2)`), `gammaGroup_le_gammaGroup_iff`, `gammaGroup_le_gammaGroup_iff_of_le` (see `## Formalization Notes`)
- **Lemma (`inclusion`)** (`VF-and-AV-2024.tex:466-469`): `Papers.arxiv_2402_05777.le_and_mod_of_sigmaMonoid_le`
- **Lemma (`converse`)** (`VF-and-AV-2024.tex:505-523`): `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset`, `sigmaMonoid_rankEq_subset_*`, `sigmaMonoid_rankGe_eq_*`
- **Theorem (`relations`) and Hasse diagram** (`VF-and-AV-2024.tex:576-627`): `Papers.arxiv_2402_05777.sigmaMonoid_le_sigmaMonoid_iff`, `Papers.arxiv_2402_05777.sigmaMonoid_covBy_iff`
- **Theorem (`2ton-2mon`)** (`VF-and-AV-2024.tex:645-653`): `Papers.arxiv_2402_05777.deltaMonoid_classification`
- **Boundary behavior at $t = n - 2$** (`VF-and-AV-2024.tex:658-660`): `Papers.arxiv_2402_05777.deltaMonoid_four_two`, `deltaMonoid_five_three`, `deltaCounterexample_mem_deltaMonoid`, `deltaCounterexample_notMem_orientedMonoid`, `deltaMonoid_sub_two_ne_classical`

## Verification

Build and check under the repository's Lean 4 configuration:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_05777'
lake exe axioms --module 'Papers.arxiv_2402_05777'
```
