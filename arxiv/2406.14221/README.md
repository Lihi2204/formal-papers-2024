# Formalization of *On unsolvable equations of prime degree* (`arXiv:2406.14221`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `Kronecker-Weber-final.tex` (Juliusz Brzeziński and Jan Stevens, *On unsolvable equations of prime degree*, `arXiv:2406.14221`, DOI `10.1080/00029890.2026.2660614`).

Three mathematical discrepancies appear in the compiled LaTeX source under the paper's standing assumptions. For each item below, the formalization provides both a compiling counterexample on genuine carriers and a proved repair under standard Lean axioms.

---

### 1. sign `+ 1/3` in the cubic radical formula (Example 17, lines 996–1002)

- **Compiled statement (`Kronecker-Weber-final.tex`, lines 996–1002)**: For Vandermonde's cubic $f(X) = X^3 + X^2 - 2X - 1$, Example 17 writes that the three roots are
  $$\frac{\sqrt[3]{28+84\sqrt{-3}}}{6} + \frac{14}{3\sqrt[3]{28+84\sqrt{-3}}} + \frac{1}{3}\;,$$
  with matching choices of the square and cubic roots.
- **Note**: Substituting $X = Y - \frac{1}{3}$ into $X^3 + X^2 - 2X - 1$ depresses the cubic to $Y^3 - \frac{7}{3}Y - \frac{7}{27} = 0$, so the constant shift is $-\frac{1}{3}$, not $+\frac{1}{3}$. Evaluating the printed expression with $+\frac{1}{3}$ does not yield a root of $f(X)$ for any choice of $s = \sqrt{-3}$ and $r = \sqrt[3]{28 + 84s}$.
- **Counterexample (`Papers/arxiv-2406.14221/VandermondeExample.lean`)**:
  - `Papers.arxiv_2406_14221.exists_vdmonde_radical_parameters` constructs $s \in \mathbb{C}$ with $s^2 = -3$ and three distinct cube roots $r_1, r_2, r_3 \in \mathbb{C}$ of $28 + 84s$.
  - `Papers.arxiv_2406_14221.erratum_vdmonde_plus_third_ne_zero` proves that for every $s, r \in \mathbb{C}$ with $s^2 = -3$ and $r^3 = 28 + 84s$, we have $r \neq 0$ and $\mathrm{aeval}(r/6 + 14/(3r) + 1/3, \mathtt{vdmondePoly}) \neq 0$.
- **Adjusted formulation (`Papers/arxiv-2406.14221/VandermondeExample.lean`)**:
  - `Papers.arxiv_2406_14221.repair_vdmonde_minus_third_eq_zero` proves $\mathrm{aeval}(r/6 + 14/(3r) - 1/3, \mathtt{vdmondePoly}) = 0$.
  - `Papers.arxiv_2406_14221.repair_vdmonde_three_distinct_roots` proves that for three pairwise distinct cube roots $r_1, r_2, r_3$ of $28 + 84s$, the values $r_i/6 + 14/(3r_i) - 1/3$ are pairwise distinct and exhaust the complex root set of $X^3 + X^2 - 2X - 1$.

---

### 2. Missing $(p-1)$-th power in cyclotomic Lagrange resolvents (Section 4, lines 1026–1031)

- **Compiled statement (`Kronecker-Weber-final.tex`, lines 1026–1031)**: Recalling Gauss' construction (citing Stewart `(21.9)`), the prose states that for any prime $p \geq 3$ there exist numbers $\beta_0, \dots, \beta_{p-2}$ such that
  $$\beta_i \in \mathbb{Z}[\varepsilon_{p-1}] \quad \text{and} \quad \varepsilon_p \in \mathbb{Q}(\varepsilon_{p-1}, \beta_0, \dots, \beta_{p-2}),$$
  where $\varepsilon_{p-1}$ is a primitive $(p-1)$-th root of unity and $\varepsilon_p$ is a primitive $p$-th root of unity.
- **Note**: If every $\beta_i$ already belonged to $\mathbb{Z}[\varepsilon_{p-1}]$, then $\mathbb{Q}(\varepsilon_{p-1}, \beta_0, \dots, \beta_{p-2}) = \mathbb{Q}(\varepsilon_{p-1})$. Over $\mathbb{Q}$, $[\mathbb{Q}(\varepsilon_{p-1}) : \mathbb{Q}] = \varphi(p - 1) < p - 1 = [\mathbb{Q}(\varepsilon_p) : \mathbb{Q}]$ for every prime $p \geq 3$, so $\varepsilon_p$ cannot belong to $\mathbb{Q}(\varepsilon_{p-1})$. The intended property of the Lagrange resolvents is $\beta_i^{p-1} \in \mathbb{Z}[\varepsilon_{p-1}]$, not $\beta_i \in \mathbb{Z}[\varepsilon_{p-1}]$.
- **Counterexample (`Papers/arxiv-2406.14221/IrreducibleRadicals.lean`)**:
  - `Papers.arxiv_2406_14221.erratum_cyclotomic_beta_not_in_previous` proves that for every prime $p \geq 3$, any primitive $(p-1)$-th root of unity $\varepsilon_1 \in \mathbb{C}$, any primitive $p$-th root of unity $\varepsilon_2 \in \mathbb{C}$, and any family $\beta : \mathrm{Fin}(p - 1) \to \mathbb{C}$ satisfying $\beta_i \in \mathbb{Z}[\varepsilon_1]$ for all $i$, necessarily $\varepsilon_2 \notin \mathbb{Q}(\varepsilon_1, \beta_0, \dots, \beta_{p-2})$.
- **Adjusted formulation (`Papers/arxiv-2406.14221/IrreducibleRadicals.lean`)**:
  - `Papers.arxiv_2406_14221.repair_lagrange_resolvents_cyclotomic` constructs explicit Lagrange resolvents $\beta_0, \dots, \beta_{p-2} \in \mathbb{C}$ satisfying $\beta_i^{p-1} \in \mathbb{Z}[\varepsilon_1]$ for all $i$ and $\varepsilon_2 \in \mathbb{Q}(\varepsilon_1, \beta_0, \dots, \beta_{p-2})$.

---

### 3. Omitted primality hypothesis on $q$ in Proposition 18 (Section 4, lines 1050–1059)

- **Compiled statement (`Kronecker-Weber-final.tex`, lines 1050–1059)**: Proposition 18 assumes $f(X) \in K[X]$ is irreducible of odd prime degree $p$ with real coefficients over a conjugation-invariant field $K \subseteq \mathbb{C}$, $K \subset L = K(\alpha)$ is normal and conjugation invariant with $\alpha^q = a \in K$ (assuming $\varepsilon_p \in K$ when $q = p$), and $f$ becomes reducible over $L$, and concludes that if $\rho = \sqrt[q]{a\bar{a}} \in K$ then all roots of $f$ are real, whereas if $\rho \notin K$ then $f$ has exactly one real root. (Note also that line 1051 writes $K(X)$ where the polynomial ring $K[X]$ is intended.)
- **Note**: The standalone proposition omits the standing Section 3 hypothesis that $q$ is prime. Both the second implication ($\rho \notin K \implies$ unique real root) and the proof sketch's deduction that $X^q - a$ is irreducible and $q = p$ fail when $q$ is composite, even when $L/K$ is normal and conjugation invariant.
- **Counterexample (`Papers/arxiv-2406.14221/Examples.lean`)**:
  - `Papers.arxiv_2406_14221.erratum_prop18_counterexample` constructs the conjugation-invariant field $K = \mathbb{Q}(i) \subseteq \mathbb{C}$, the irreducible real-coefficient cubic $f(X) = X^3 + X^2 - 2X - 1 \in K[X]$ of degree $p = 3$, and the composite exponent $q = 28$ with $a = 128 \in K$ and $\alpha = \zeta_7 \sqrt[4]{2} \notin K$ ($\alpha^{28} = 128$). It verifies that $K(\alpha) = \mathbb{Q}(i, \zeta_7, \sqrt[4]{2})$ is normal and conjugation invariant over $K$, $f$ becomes reducible over $K(\alpha)$ because $\zeta_7 + \zeta_7^{-1} \in K(\alpha)$, and $\rho = \sqrt{2} \notin K$, yet $f$ has $3$ real roots rather than $1$.
- **Adjusted formulation (`Papers/arxiv-2406.14221/KroneckerTheorem.lean`)**:
  - `Papers.arxiv_2406_14221.weber_radNorm_dichotomy` restores the hypothesis `hq : q.Prime` and proves both directions of the $\rho \in K$ vs. $\rho \notin K$ dichotomy in full generality.

## Source & Attribution

- **Title**: *On unsolvable equations of prime degree*
- **Author(s)**: Juliusz Brzeziński, Jan Stevens
- **Copyright**: Copyright © 2026 Juliusz Brzeziński, Jan Stevens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14221v3 (`arXiv:2406.14221v3`); DOI: https://doi.org/10.1080/00029890.2026.2660614; arXiv math.NT (2026); compiled source `Kronecker-Weber-final.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of all compiled mathematical definitions, lemmas, propositions, theorems, remarks, and worked examples in Juliusz Brzeziński and Jan Stevens, *On unsolvable equations of prime degree* (`Kronecker-Weber-final.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms, no unproved hypotheses, and all declarations encapsulated in `namespace Papers.arxiv_2406_14221`.

Three compiled-source statement discrepancies are documented in `## Formalization Notes`, accompanied by explicit compiling counterexamples on genuine mathematical carriers and proved adjusted formulations:
1. **Example 17** (`lines 996–1002`): the cubic radical formula for $X^3 + X^2 - 2X - 1$ prints $+1/3$ instead of $-1/3$.
2. **Section 4** (`lines 1026–1031`, citing Stewart `(21.9)`): prose writes $\beta_i \in \mathbb{Z}[\varepsilon_{p-1}]$ instead of $\beta_i^{p-1} \in \mathbb{Z}[\varepsilon_{p-1}]$.
3. **Proposition 18** (`lines 1050–1059`): omits the prime hypothesis on the radical exponent $q$ when stating the $\rho = \sqrt[q]{a\bar{a}}$ dichotomy.

For Figure 1 (lines 317–326), the mathematical content of the graph of $f(X) = X^5 - 4X - 2$ (its derivative roots $\pm \sqrt[4]{4/5}$, local extrema, exact real-root count $3$, and unsolvability by radicals) is proved analytically in `Examples.lean`; purely historical and pedagogical commentary in the prose makes no additional theorem-level claims beyond the formalized items below.

---

## Module Map

- **`Papers/arxiv-2406.14221.lean`** — Top-level umbrella module re-exporting all eight implementation submodules.
- **`Papers/arxiv-2406.14221/Defs.lean`** — Core predicates and constructions on canonical `Mathlib` and `PaperLib` carriers (`Subfield ℂ`, `IntermediateField`, `Polynomial`, `IntermediateField.IsRadicalStep`, `IntermediateField.IsRadicalTower`, `solvableByRad`): `IsConjInvariant`, `conjRingEquiv`, `HasRealCoeffs`, `complexRoots`, `realRoots`, `IsPrimeRadicalStep`, `IsPrimeRadicalTowerChain`, `IsConjInvariantPrimeRadicalChain`, `IsPolySolvableByRadicals`, `IsIrreducibleRadical`, `IsReducibleRadical`, `IsPolySolvableByIrreducibleRadicals`, and `radNorm`.
- **`Papers/arxiv-2406.14221/FieldExtensions.lean`** — Field extension preliminaries (Lemmas 3–6, Remark 7, Lemmas 8–10, Proposition 16): Simple Extension Theorem, Tower Law, field isomorphism extension lemmas, normal fixing-subgroup injectivity, prime-degree binomial splitting fields and Galois groups, Nagell's Lemma, coprime-degree irreducibility, Epstein's Proposition, and equal-degree factorization over normal extensions.
- **`Papers/arxiv-2406.14221/ConjInvariantChain.lean`** — Prime-exponent refinement of radical towers, algebraic and conjugation properties of `radNorm` (Lemma 12), construction of conjugation-invariant prime-degree radical chains (Lemma 11, Remark 13), first reducibility step localization, and existence of a real root for odd-degree real-coefficient polynomials.
- **`Papers/arxiv-2406.14221/GaloisTheorem.lean`** — Solvable transitive permutation groups of prime degree, Galois' Theorem on solvability by radicals vs. two-root generation of the splitting field (Theorem 2), and Kronecker's Theorem deduced from Galois' Theorem (`kronecker_of_galois`).
- **`Papers/arxiv-2406.14221/IrreducibleRadicals.lean`** — Gauss' theorem expressing roots of unity by irreducible prime-degree radicals, equivalence between solvability by radicals and solvability by irreducible radicals (`isPolySolvableByRadicals_iff_isPolySolvableByIrreducibleRadicals`), the conjugation-invariant irreducible radical chain of Pan–Chen and Skopenkov, and the cyclotomic Lagrange resolvent formalization note and repair (`erratum_cyclotomic_beta_not_in_previous`, `repair_lagrange_resolvents_cyclotomic`).
- **`Papers/arxiv-2406.14221/KroneckerTheorem.lean`** — Elementary Case I / Case II proof of Kronecker's Theorem over conjugation-invariant subfields of `ℂ` (`thmOurKronecker`, Theorem 14) and subfields of `ℝ` (`kronecker_theorem`, `kronecker_theorem_subfieldReal`, Theorem 1), unified cyclic-Galois proof (Remark 15), Weber's real-radical step (`weber_step_real_radical`), the repaired `radNorm` dichotomy (`weber_radNorm_dichotomy`, Proposition 18), and the discriminant sign criterion modulo $4$ (`discr_sign_of_hasRealCoeffs`, `discr_sign_of_subfieldReal`, `kronecker_discr_mod_four`).
- **`Papers/arxiv-2406.14221/Examples.lean`** — Unsolvable quintic $X^5 - 4X - 2$ and Figure 1 analysis (`quinticExample*`), solvable cubic $X^3 - 2$ (`cubicTwo*`), indispensability of irreducibility in Weber–Wellstein's formulation of Proposition 16 (`erratum_epstein_requires_irreducible`), and the $q = 28$ counterexample over $\mathbb{Q}(i)$ showing primality of $q$ is essential in Proposition 18 (`erratum_prop18_counterexample`).
- **`Papers/arxiv-2406.14221/VandermondeExample.lean`** — Example 17: Vandermonde's cubic $X^3 + X^2 - 2X - 1$ ($\Delta = 49$), Sophie Germain maximal real subfields (`sophieGermain_maximalRealSubfield`), the reducible-radical construction for $\alpha = \zeta_7 \sqrt[7]{11}$ (`vdmonde_reducible_radical_phenomenon`), cyclotomic automorphisms (`vdmonde_cyclotomic_automorphisms`), joint non-vacuity witness (`vdmondePoly_solvable_and_kronecker_witness`), and the cubic radical formalization note witness and repair (`erratum_vdmonde_plus_third_ne_zero`, `repair_vdmonde_minus_third_eq_zero`, `repair_vdmonde_three_distinct_roots`).

---

## Source-to-Lean Correspondence

| Source item (`Kronecker-Weber-final.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1 (L215–220) | `kronecker_theorem`, `kronecker_theorem_subfieldReal`, `kronecker_theorem_subfieldReal_all_real` | `KroneckerTheorem.lean` |
| Theorem 2 (L257–263) & deduction (L265–267) | `galois_theorem_prime_degree`, `galois_theorem_prime_degree_splittingField`, `kronecker_of_galois` | `GaloisTheorem.lean` |
| Figure 1 & $X^5 - 4X - 2$ (L310–326) | `quinticExample`, `quinticExampleBot`, `quinticExample_irreducible`, `quinticExample_deriv_roots`, `quinticExample_realRoots_card`, `quinticExample_not_solvableByRadicals` | `Examples.lean` |
| Lemma 3 (L434–440) | `simple_extension_finrank`, `simple_extension_powerBasis`, `simple_extension_unique_repr` | `FieldExtensions.lean` |
| Lemma 4 (L442–444) | `tower_law` | `FieldExtensions.lean` |
| Lemma 5 (L468–479) | `isomorphism_simple_root`, `isomorphism_splitting_field` | `FieldExtensions.lean` |
| Lemma 6 (L484–486) & Remark 7 (L495–506) | `normal_exists_algEquiv_of_root`, `normal_fixedField_fixingSubgroup`, `normal_fixedField_aut_eq_bot`, `normal_fixingSubgroup_injective` | `FieldExtensions.lean` |
| Section 2.2 radical definitions & irreducibility equivalence (L510–538) | `IsPrimeRadicalStep`, `IsPrimeRadicalTowerChain`, `IsPolySolvableByRadicals`, `IsIrreducibleRadical`, `IsReducibleRadical`, `IsPolySolvableByIrreducibleRadicals`; `exists_prime_radical_tower_of_isRadicalTower`; `isPolySolvableByRadicals_iff_isPolySolvableByIrreducibleRadicals` | `Defs.lean`, `ConjInvariantChain.lean`, `IrreducibleRadicals.lean` |
| Lemma 8 (L549–566) | `adjoin_rootSet_binomial_eq`, `binomial_splitting_field_eq`, `binomial_reducible_iff_exists_pow_eq`, `binomial_reducible_iff_has_root`, `binomial_irreducible_galois_cyclic`, `primitive_root_splitting_galois_cyclic`, `binomial_reducible_primitive_root_splitting` | `FieldExtensions.lean` |
| Lemma 9 (L597–601) & coprime remark (L613) | `nagell_lemma`, `irreducible_of_coprime_finrank`, `irreducible_of_coprime_finrank_prime` | `FieldExtensions.lean` |
| Lemma 10 (L622–626) | `normal_irreducible_factors_same_natDegree`, `normal_splits_of_irreducible_prime_degree_not_irreducible` | `FieldExtensions.lean` |
| Lemma 11 (L647–652) & Remark 13 (L699–708) | `conjInvariant_adjoin_radNorm_adjoin`, `exists_conjInvariant_prime_radical_chain`, `exists_conjInvariant_prime_radical_chain_of_solvable` | `ConjInvariantChain.lean` |
| Lemma 12 (L690–696) | `radNorm`, `ofReal_radNorm_eq_mul_star`, `ofReal_radNorm_mem_adjoin_pair`, `ofReal_radNorm_mem_of_reducible` | `Defs.lean`, `ConjInvariantChain.lean` |
| Theorem 14 (L726–732) & odd real root (L736–737) | `exists_real_root_of_hasRealCoeffs_odd`, `thmOurKronecker` | `ConjInvariantChain.lean`, `KroneckerTheorem.lean` |
| Remark 15 (L839–859) | `intermediateField_root_eq_of_isCyclic_normal`, `kronecker_case_unified_cyclic` | `KroneckerTheorem.lean` |
| Weber real-radical case (L882–904) | `weber_step_real_radical` | `KroneckerTheorem.lean` |
| Proposition 16 (L922–931) | `epstein_proposition`, `erratum_epstein_requires_irreducible` | `FieldExtensions.lean`, `Examples.lean` |
| Example 17 (L958–1005) | `vdmondePoly*`, `vdmonde_zeta_add_conj_root`, `sophieGermain_maximalRealSubfield`, `vdmonde_minpoly`, `vdmonde_reducible_radical_phenomenon`, `vdmonde_cyclotomic_automorphisms`, `vdmondePoly_solvable_and_kronecker_witness`, `erratum_vdmonde_plus_third_ne_zero`, `repair_vdmonde_minus_third_eq_zero`, `repair_vdmonde_three_distinct_roots` | `VandermondeExample.lean` |
| Section 4 Gauss & Pan–Chen / Skopenkov chain (L1013–1034) | `exists_conjInvariant_irreducible_prime_radical_chain_rootOfUnity`, `exists_irreducible_prime_radical_chain_rootOfUnity`, `exists_conjInvariant_irreducible_prime_radical_chain_of_solvable`, `erratum_cyclotomic_beta_not_in_previous`, `repair_lagrange_resolvents_cyclotomic` | `IrreducibleRadicals.lean` |
| Proposition 18 (L1050–1059) | `weber_radNorm_dichotomy` (repaired with `q.Prime`), `erratum_prop18_counterexample` | `KroneckerTheorem.lean`, `Examples.lean` |
| Discriminant sign & $p \bmod 4$ (L1072–1077) | `discr_sign_of_hasRealCoeffs`, `discr_sign_of_subfieldReal`, `kronecker_discr_mod_four`, `cubicTwo_solvable_one_real_root` | `KroneckerTheorem.lean`, `Examples.lean` |
