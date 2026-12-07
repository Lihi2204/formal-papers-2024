# A note on the $V$-invariant (`arXiv:2401.00022v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Aldo Conca's paper *A note on the $V$-invariant*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *A note on the 𝑉-invariant*
- **Author(s)**: Aldo Conca
- **Copyright**: Copyright © 2024 Aldo Conca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00022v1 (`arXiv:2401.00022v1`); DOI: https://doi.org/10.1090/proc/16767; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and remark compiled in `main.tex` — together with all cited commutative-algebra prerequisites (homogeneous prime filtrations, Ratliff's asymptotic colon lemma, Brodmann's asymptotic stability of associated primes, finite generation of the Rees algebra over a reduction, and the bigraded minimum-degree eventual linearity theorem over an $\mathbb{N}$-graded Noetherian base ring) — is proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2401_00022` and are re-exported by `Papers/arxiv_2401_00022.lean`:

- `Papers/arxiv_2401_00022/Defs.lean`:
  Defines the $v$-invariant `vInvariant`, the set of strictly larger associated primes `strictlyLargerAssPrimes`, their product `productLargerAssPrimes`, the ideal $I : (P + Q^\infty)$ (`colonAddSaturation`), and the graded degree-$w$ quotient `colonQuotDeg`. Proves existence of homogeneous realizing elements (`exists_homogeneous_colon_eq_of_mem_associatedPrimes`) and **Lemma 1.2** (`lemma_main2`, `lemma_main2_quotient`).
- `Papers/arxiv_2401_00022/BigradedLinearity.lean`:
  Equips $R[y_1, \dots, y_c]$ with the $\mathbb{N}^2$-bigraded ring structure `mvPolyBigrade` ($\deg x = (s, 0)$ for $x \in R_s$, $\deg y_i = (d_i, 1)$) and proves Conca's adaptation of Bruns–Conca–Varbaro [BCV, 3.3] / Bruns–Conca–Raicu–Varbaro [BCRV, 8.3.4] (`exists_eventually_linear_minDeg`): for any finitely generated bigraded $R[y_1, \dots, y_c]$-module $U$ that is eventually non-vanishing in the second degree, $n \mapsto \min\{w : U_{(w, n)} \neq 0\}$ is eventually linear in $n$ with leading coefficient in $\{d_1, \dots, d_c\}$ and constant term in $\mathbb{Z}$.
- `Papers/arxiv_2401_00022/MainTheorem.lean`:
  Equips the Rees algebra $\mathcal{R}(I)$ with its bigrading `reesBigrade`, constructs the extended ideals $\mathcal{I}, \mathcal{P}, \mathcal{Q}$, the colon ideals $A = \mathcal{I} :_{\mathcal{R}} \mathcal{P}$ and $B = \mathcal{I} :_{\mathcal{R}} (\mathcal{P} + \mathcal{Q}^\infty)$, and the bigraded module $H = A/B$ (`reesQuotH`), relates $H_{(w, n)}$ to $v_P(I^{n+1})$ via Ratliff's lemma and Lemma 1.2 (`vInvariant_pow_succ_eq_sInf`), and proves **Theorem 1.1** (`theorem_main1`, `theorem_main1_of_noetherian`) and **Remark 1.3** (`reesAlgebra_moduleFinite_of_isReduction`, `remark_reduction`, `remark_reduction_leadingCoeff`).
- `Papers/arxiv_2401_00022/Examples.lean`:
  Concrete polynomial ring verifications over $\mathbb{Q}$ (`MvPolynomial (Fin 1) ℚ` and `MvPolynomial (Fin 2) ℚ`), including the exact formula $v_{(x)}((x^2)^n) = 2n - 1$ (exhibiting a negative constant term $b = -1$), a proper homogeneous reduction $(x^2, y^2) \subsetneq (x^2, xy, y^2)$ instantiating Remark 1.3, and an embedded prime example $(x) \subsetneq (x, y) \in \mathrm{Ass}(\mathbb{Q}[x, y]/(x^2, xy))$ instantiating Lemma 1.2.

### Supporting Reusable Library Modules

- `PaperLib/RingTheory/GradedAlgebra/GradedPrimeFiltration.lean`:
  Homogeneous associated primes, homogeneous prime filtrations for finitely generated graded modules over Noetherian rings graded by a linearly ordered cancellative commutative monoid (`Submodule.exists_homogeneous_prime_filtration`), and finiteness of associated primes across all graded pieces (`Submodule.finite_iUnion_associatedPrimes_grade`).
- `PaperLib/RingTheory/Filtration/BrodmannStability.lean`:
  Ratliff's asymptotic colon stability lemma (`Ideal.exists_colonIdeal_pow_smul_eq`, `Ideal.exists_colon_pow_eq`), Brodmann's asymptotic stability theorem for $\mathrm{Ass}_R(M / I^n M)$ and $\mathrm{Ass}_R(R / I^n)$ (`Ideal.associatedPrimes_quotient_pow_smul_eventually_constant`, `Ideal.associatedPrimes_quotient_pow_eventually_constant`), and the set of asymptotic associated primes `Ideal.asymptoticAssociatedPrimes`.

## Formalization Notes

Source: Aldo Conca, *A note on the $V$-invariant*, `arXiv:2401.00022v1` (`main.tex`).
