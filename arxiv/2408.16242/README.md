# Harada's Conjecture II and Gramian Determinants (`arXiv:2408.16242v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Toshiyuki Abe, *Harada's conjecture II and Gramian determinants*
(`arXiv:2408.16242v1`). All definitions, theorems, lemmas, propositions, corollaries, examples,
and remarks in the compiled source are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Toshiyuki Abe, *Harada's conjecture II and Gramian determinants*, `arXiv:2408.16242v1`
(`main.tex`). Each entry cites the exact compiled location, provides
a verified Lean 4 counterexample under the paper's standing assumptions, and states the sharp
repair proved in this formalization.

### 1. Theorem 3.8 (eq. `(3.10)`, `main.tex` lines 970–976)

- **Original claim**: For a finite group $G$ and central subgroup $Z \le Z(G)$, equation
  `(3.10)` states
  $$
    h(G)^2 = \Bigl(\prod_{N \le Z} \kappa_N(G)^{|Z/N|}\Bigr)^2
      \prod_{\phi \in \mathrm{Irr}(Z)} \mu_{\bar\phi}(G / \ker \phi).
  $$
- **Issue**: Grouping $\prod_{\phi \in \mathrm{Irr}(Z)} \kappa_{\ker \phi}(G)$ by the subgroup
  $N = \ker \phi \le Z$ yields the exponent $|\{\phi \in \mathrm{Irr}(Z) \mid \ker \phi = N\}|$
  (the number of characters of $Z$ with kernel *equal* to $N$, which is $\varphi(|Z/N|)$ when
  $Z/N$ is cyclic and $0$ otherwise), rather than $|Z/N| = |\{\phi \in \mathrm{Irr}(Z) \mid N \le \ker \phi\}|$.
- **Counterexample**: On $G = D_8 \times C_2$ (`CounterG`) with central subgroup
  $Z = Z(D_8) \times C_2 \le Z(G)$ (`counterZ`), the subgroup $Z_1 = Z(D_8) \times \{1\} \le Z$
  satisfies $\kappa_{Z_1}(G) > 1$ while
  $|\{\phi \in \mathrm{Irr}(Z) \mid \ker \phi = Z_1\}| = 1 < 2 = |Z/Z_1|$. Hence the paper's
  right-hand side is strictly larger than $h(G)^2$. Formalized in
  `Papers.arxiv_2408_16242.erratum_thm3_8_counterexample`
  (`Papers/arxiv-2408.16242/ErrataCounterexamples.lean`).
- **Formalization**: Replacing the exponent $|Z/N|$ by
  $|\{\phi \in \mathrm{Irr}(Z) \mid \ker \phi = N\}|$ yields the exact identity proved in
  `Papers.arxiv_2408_16242.haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot`
  (`Papers/arxiv-2408.16242/CentralQuotient.lean`).

### 2. Proof of Proposition 4.8 (`main.tex` line 1757)

- **Original claim**: For an arbitrary prime $p$ and $d > 2$, the proof of Proposition 4.8
  writes "$Z := \langle x^{p^{d-2}} \rangle = G'$ is of order $2$."
- **Issue**: For $M(p^d)$, $Z = G'$ has order $p$ rather than $2$; line 1758 immediately uses
  $|Z(G)/Z| = p^{d-3}$ (which requires $|Z| = p$ since $|Z(G)| = p^{d-2}$).
- **Counterexample**: For $p = 3$ and $d = 3$ (`ModularMaximalCyclicGroup 3 0`), $|G'| = 3 \ne 2$.
  Formalized in `Papers.arxiv_2408_16242.erratum_prop4_5_proof_order_counterexample`
  (`Papers/arxiv-2408.16242/ErrataCounterexamples.lean`).
- **Formalization**: Using $|Z| = p$, Proposition 4.8 holds as stated for all primes $p$ and $d \ge 3$
  (`Papers.arxiv_2408_16242.haradaNumber_modularMaximalCyclicGroup` in
  `Papers/arxiv-2408.16242/NilpotentClassTwo.lean`).

### 3. Proposition 4.9 (`main.tex` lines 1762 and 1770)

- **Original claim**: Proposition 4.9 states that for any integer $n \ge 2$,
  $h(\mathrm{SD}_{2^n}) = 2^{2(n-2)} = |G'|^2$ (while the presentation on line 1767 specifies
  $n \ge 4$).
- **Issue**: Substituting $n = 3$ into the defining presentation
  $\langle \sigma, \tau \mid \sigma^{2^{n-1}} = \tau^2 = 1,\, \sigma^\tau = \sigma^{2^{n-2}-1} \rangle$
  gives $\sigma^\tau = \sigma$, defining the abelian group $C_4 \times C_2$ of order $8$, for
  which $h(G) = 1 \ne 4 = 2^{2(3-2)}$ and $|G'| = 1 \ne 2$. (At $n = 2$, $2^{n-2} - 1 = 0$ does
  not define an automorphism of $\langle \sigma \rangle$.)
- **Counterexample**: Formalized at $n = 3$ via `SD8PresentationGroup` in
  `Papers.arxiv_2408_16242.erratum_prop4_6_n3_counterexample`
  (`Papers/arxiv-2408.16242/ErrataCounterexamples.lean`).
- **Formalization**: Restricting to $n \ge 4$ (`n = k + 4`, `SemidihedralGroup k`), Proposition 4.9
  holds in full (`Papers.arxiv_2408_16242.haradaNumber_semidihedralGroup` and
  `Papers.arxiv_2408_16242.haradaNumber_semidihedralGroup_eq_card_commutator_sq` in
  `Papers/arxiv-2408.16242/Semidihedral.lean`).

### 4. Proof of Corollary 4.14 (`main.tex` lines 1979 and 1993)

- **Original claim**: For a central subgroup $H_i \le Z(G_i)$ of prime order $p$, the proof of
  Corollary 4.14 states that $I(G_i, H_i)_{H_i} \ne \emptyset$ if and only if $H_i \subset G_i'$
  (line 1979), and concludes that when $I(G_1, H_1)_{H_1} = I(G_2, H_2)_{H_2} = \emptyset$ one
  has $Z \cap G' = \{1\}$ (line 1993).
- **Issue**: The forward implication $I(G, H)_H \ne \emptyset \implies H \le G'$ is valid
  (`le_commutator_of_orbitIndexCard_ne_zero`), since a class $g^G$ stabilized by $h \in H$
  satisfies $h = [a, g] \in G'$. However, the converse fails because $I(G, H)_H \ne \emptyset$
  requires a generator of $H$ to be a *single* commutator $[a, g]$, whereas $H \le G'$ only
  requires it to be a *product* of commutators.
- **Counterexample**: For every prime $p$, the nilpotent class-2 group of order $p^{10}$ obtained
  as the central extension of $(\mathbb{Z}/p\mathbb{Z})^4$ by
  $\bigwedge^2 (\mathbb{Z}/p\mathbb{Z})^4 \cong (\mathbb{Z}/p\mathbb{Z})^6$ with
  $H = \langle e_0 \wedge e_1 + e_2 \wedge e_3 \rangle \le Z(G)$ has $|H| = p$ and $H \le G'$,
  yet $e_0 \wedge e_1 + e_2 \wedge e_3$ is not a pure $2$-vector, so no element of $H \setminus \{1\}$
  is a single commutator and $I(G : H)_H = \emptyset$. Formalized in
  `Papers.arxiv_2408_16242.exists_prime_center_le_commutator_orbitIndexCard_eq_zero`
  (`Papers/arxiv-2408.16242/CentralProducts.lean`).
- **Formalization**: Corollary 4.14 itself remains unconditionally true without invoking that equivalence,
  using the divisibility $|G'| \mid |G_1'| \cdot |G_2'|$ (or $|G'| = |G_1'| \cdot |(G_2/H_2)'|$
  when $H_1 \le G_1'$ and $|G'| = |(G_1/H_1)'| \cdot |G_2'|$ when $H_2 \le G_2'$) together with
  $|I(G_i : H_i)_{\{1\}}| \ge 1$ (since the trivial class always has trivial stabilizer). Proved
  in `Papers.arxiv_2408_16242.card_commutator_dvd_haradaNumber_centralProduct`
  (`Papers/arxiv-2408.16242/CentralProducts.lean`).

## Source & Attribution

- **Title**: *Harada's conjecture II and Gramian determinants*
- **Author(s)**: Toshiyuki Abe
- **Copyright**: Copyright © 2024 Toshiyuki Abe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16242 (`arXiv:2408.16242v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Library Background

- [`PaperLib/RepresentationTheory/CharacterTable/HaradaNumber.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/CharacterTable/HaradaNumber.lean):
  paper-independent definition of Harada's number `Group.haradaNumber`, basic properties
  (positivity, isomorphism invariance, abelian value `1`, concrete $D_8$ evaluation `4`), and
  canonical `Prop` definitions `Group.HaradaConjectureII` and `Group.HaradaChigiraConjecture`.

## Paper Module Map

All paper declarations live in `namespace Papers.arxiv_2408_16242` and are re-exported by
[`Papers/arxiv-2408.16242.lean`](Papers/arxiv_2408_16242/).

| Module | Paper Section / Results | Key Declarations |
|---|---|---|
| [`GramianDefs.lean`](Papers/arxiv_2408_16242/GramianDefs.lean) | Section 2.1 (trace form, Gramian determinants, involution on $Z(\mathbb{C}G)$) | `traceForm`, `gramDet`, `gramDet_kronecker`, `gramDet_sigma_orthogonal`, `centerConj`, `centerInner`, `cVal`, `gammaVal`, `muVal` |
| [`GramianCriterion.lean`](Papers/arxiv_2408_16242/GramianCriterion.lean) | Section 2.2: Theorem 2.3 (`thm3-1`), Proposition 2.4 (`prop3-3`) | `muVal_eq_haradaNumber_sq`, `exists_int_eq_gammaVal`, `haradaNumber_mem_int_iff_cVal_dvd_gammaVal`, `haradaNumber_mem_int_iff_muVal_mem_int`, `muVal_prod`, `haradaNumber_prod` |
| [`CentralDefs.lean`](Papers/arxiv_2408_16242/CentralDefs.lean) | Section 3.1 (central characters, idempotents $e_\phi$, $Z$-orbits, $\gamma_\phi$, $c_\phi$, $\mu_\phi$, $\kappa_N$) | `centralKer`, `centralIdempotent`, `annZ`, `orbitAnnZ`, `orbitIndexCard`, `gammaPhi`, `cPhi`, `muPhi`, `kappa`, `inducedChar` |
| [`CentralBasis.lean`](Papers/arxiv_2408_16242/CentralBasis.lean) | Sections 3.1–3.2: Lemma 3.1 (`lemma3-1`), eq. `(3.2)`, Lemma 3.2 (`lemma2-2`), Theorem 3.4 (`thm3-7`) | `sum_orbitIndexCard_eq_quotient`, `norm_det_charMatrix_sq`, `phiBasis`, `finrank_phiIdeal_eq_sum_orbitIndexCard`, `finrank_phiIdeal_eq_quotient`, `muVal_eq_prod_muPhi` |
| [`CentralInvariance.lean`](Papers/arxiv_2408_16242/CentralInvariance.lean) | Isomorphism invariance of central Gramian invariants | `orbitIndexCard_congr`, `gammaPhi_congr`, `cPhi_congr`, `muPhi_congr`, `kappa_congr` |
| [`CentralQuotient.lean`](Papers/arxiv_2408_16242/CentralQuotient.lean) | Section 3.3: Lemma 3.5 (`lemma3-6`), Proposition 3.6 (`prop4-12`), Corollary 3.7 (`coro4-13`), amended Theorem 3.8 (`thm4-12`), Corollary 3.9 (`Prime`), Remark 3.10 | `gammaPhi_eq_kappa_sq_mul_quotient`, `cPhi_eq_quotient`, `muPhi_eq_kappa_sq_mul_quotient`, `muPhi_one`, `haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot`, `muVal_eq_prime_pow_mul_prod_Ico`, `haradaNumber_eq_prime_pow_mul_prod_of_two_lt`, `haradaNumber_int_of_prime_center` |
| [`Abelian.lean`](Papers/arxiv_2408_16242/Abelian.lean) | Section 4.1: Proposition 4.1 | `gammaPhi_of_isMulCommutative`, `cPhi_of_isMulCommutative`, `muPhi_of_isMulCommutative` |
| [`DihedralOdd.lean`](Papers/arxiv_2408_16242/DihedralOdd.lean), [`DihedralCore.lean`](Papers/arxiv_2408_16242/DihedralCore.lean), [`Dihedral.lean`](Papers/arxiv_2408_16242/Dihedral.lean) | Section 4.2: Proposition 4.2 (`prop4-222`) | `haradaNumber_dihedralGroup`, `haradaNumber_dihedralGroup_eq_card_commutator`, `card_commutator_dvd_haradaNumber_dihedralGroup` |
| [`QuaternionCore.lean`](Papers/arxiv_2408_16242/QuaternionCore.lean), [`Quaternion.lean`](Papers/arxiv_2408_16242/Quaternion.lean) | Section 4.3: Proposition 4.3 (`prop4-34`) | `haradaNumber_quaternionGroup`, `haradaNumber_quaternionGroup_eq_card_commutator_sq`, `card_commutator_dvd_haradaNumber_quaternionGroup` |
| [`NilpotentClassTwo.lean`](Papers/arxiv_2408_16242/NilpotentClassTwo.lean) | Section 4.4: Proposition 4.4 (`prop3-23`), Remarks 4.5–4.7, Proposition 4.8 (`prop-Mp`) | `haradaNumber_sq_of_quot_abelian`, `haradaNumber_of_quot_abelian_nat_pow`, `card_commutator_dvd_haradaNumber_of_quot_abelian`, `haradaNumber_modularMaximalCyclicGroup` |
| [`Semidihedral.lean`](Papers/arxiv_2408_16242/Semidihedral.lean) | Section 4.4: Proposition 4.9 (`propsd`, $n \ge 4$) | `gammaPhi_semidihedralGroup`, `cPhi_semidihedralGroup`, `muPhi_semidihedralGroup`, `haradaNumber_semidihedralGroup`, `haradaNumber_semidihedralGroup_eq_card_commutator_sq` |
| [`CyclicMaximalOdd.lean`](Papers/arxiv_2408_16242/CyclicMaximalOdd.lean), [`CyclicMaximal.lean`](Papers/arxiv_2408_16242/CyclicMaximal.lean) | Section 4.4: Remark 4.10 following Proposition 4.9 (Suzuki's classification for $p = 2$ and odd $p$) | `nonempty_mulEquiv_modularMaximalCyclicGroup_of_odd_prime`, `nonabelian_two_group_cyclic_maximal_classification`, `card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal`, `haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal` |
| [`CentralProducts.lean`](Papers/arxiv_2408_16242/CentralProducts.lean) | Section 4.5: Theorem 4.11 (`propcross`, `CP003`), Remark 4.12, Example 4.13, Corollary 4.14 | `muVal_centralProduct`, `haradaNumber_centralProduct`, `haradaNumber_centralProduct_rat`, `haradaNumber_centralProduct_bot`, `haradaNumber_centralProduct_prod_self`, `card_commutator_dvd_haradaNumber_centralProduct`, `exists_prime_center_le_commutator_orbitIndexCard_eq_zero` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2408_16242/ErrataCounterexamples.lean) | Counterexamples for formalization notes | `erratum_thm3_8_counterexample`, `erratum_prop4_5_proof_order_counterexample`, `erratum_prop4_6_n3_counterexample` |

## Scope & Verification Notes

- All theorems are proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Four discrepancies identified in `arXiv:2408.16242v1` (in Theorem 3.8, the proof of Proposition
  4.8, Proposition 4.9's lower bound on $n$, and an intermediate equivalence in the proof of
  Corollary 4.14) are documented in `## Formalization Notes` with explicit counterexamples and
  sharp amended statements/proofs.
