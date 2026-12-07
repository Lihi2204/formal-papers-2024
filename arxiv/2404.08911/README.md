# Link Patterns and Elliptic Hecke Algebra (`arXiv:2404.08911v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911v2`, *Journal of the London Mathematical Society*, 2026, DOI `10.1112/jlms.70648`).

All declarations live in `namespace Papers.arxiv_2404_08911` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Link patterns and elliptic Hecke algebra*
- **Author(s)**: Andrzej Weber
- **Copyright**: Copyright © 2024–2026 Andrzej Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08911v2 (`arXiv:2404.08911v2`); DOI: https://doi.org/10.1112/jlms.70648; *Journal of the London Mathematical Society* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Sections | Key Contents |
| --- | --- | --- |
| [`ThetaDelta.lean`](Papers/arxiv_2404_08911/ThetaDelta.lean) | Sec. 5–6 | Normalized odd Jacobi theta `normTheta` (`IsOddRiemannTheta`), Kronecker functions `ellF` and `ellDelta`, quasi-periodicity, Fay blow-up, Weierstrass quadratic, braid and flip four-term identities, and Appell–Humbert line-bundle cocycle `lineBundleFactor`. |
| [`LinkPatterns.lean`](Papers/arxiv_2404_08911/LinkPatterns.lean) | Sec. 3, 8, 14, 17 | `LabelledLinkPattern`, `IsLinkPattern`, `minLinkPattern`, commuting `S_r × S_m` actions, 2-nilpotent matrices `patternMatrix` and `B_m`-orbits `minOrbitClosure`, node weights `minNodeWeight`, six moves, minimal-length representatives `IsMinLengthRep`, inversion-weight multiset invariance, and extension `extendLinkPattern`. |
| [`DemazureAlgebra.lean`](Papers/arxiv_2404_08911/DemazureAlgebra.lean) | Sec. 9, 11–12 | Elliptic Demazure operators `ellDemazure` and `ellDemazureBar`, Theorem 11.1 (`ellDemazure_braid`, `ellDemazure_quad`), Weyl group representation (`weylDemazure`, `weylDemazureBar`), bundle-type purity Lemma 12.1 and Corollary 12.2, cocycle `phiCocycle`, and Theorem 12.3. |
| [`EllipticClasses.lean`](Papers/arxiv_2404_08911/EllipticClasses.lean) | Sec. 8, 13–14, 16 | Minimal elliptic class `ellMinClass` and exact line-bundle type `ellMinType`, loose-node annihilation, reduced-word bridge to `invWeightMultiset`, `ellClassPerm` and `ellClassBarPerm` word independence (Corollaries 14.1 and 14.2), and the `m = 4, r = 2` resolution charts, Jacobians, and flip identity (Corollary 16.1). |
| [`MainTheorems.lean`](Papers/arxiv_2404_08911/MainTheorems.lean) | Sec. 15, 17 | Non-degeneracy locus `EllClassNondeg`, general `(m, r)` flip relation `flip_general_bar`, stabilizer invariance `stabilizer_invariance_bar`, Theorem 15.1 (`ellClassBarPerm_eq_of_smul_eq`), Theorem 17.3 (`ellClassPerm_eq_of_isMinLengthRep`), canonical classes `ellLinkClass`, and the Section 17 `m = 4, r = 2` example. |
| [`SchubertVarieties.lean`](Papers/arxiv_2404_08911/SchubertVarieties.lean) | Sec. 7, 18 | Top-block permutation embeddings `embedTopPerm`, minimal-length permutation link patterns `permLinkPattern`, `euEllM`, `euEllFl`, `borelEllClass`, `ellRed`, `ellLocRed`, cancellation and fixed-point specialization, Theorem 18.2 (`schubertEll_eq_ellLocRed`), and Section 7 dual recursions `bsRecursionOp`. |
| [`WeightAndDivisors.lean`](Papers/arxiv_2404_08911/WeightAndDivisors.lean) | Sec. 19–20 | Elliptic weight quotient `ellWeightQuot`, fixed-point specialization to `euEllFl` / `0`, Corollary 19.1 (`ellWeightQuot_rMatrix_step`, `ellWeight_eq_ellWeightQuot`), `n = 3` Example (`example_weight_n3`), boundary-divisor multiplicities `boundaryMult` and `wordBoundaryMults`, `m = 3, r = 1` resolution chart and multiplicities, and concrete `normTheta UpperHalfPlane.I` witnesses. |

## Scope & Coordinates

- All algebraic identities are proved over arbitrary fields `K` equipped with an odd Riemann theta function `[IsOddRiemannTheta θ]` (using additive coordinates corresponding to the paper's multiplicative torus coordinates, so multiplicative ratios `a / b` appear as differences `a - b` and `μ_i := μ_i⁻¹` as `μ ↦ -μ`), and instantiated concretely on the normalized odd Jacobi theta function `normTheta τ` over `ℂ` for `τ ∈ UpperHalfPlane` (built on `UpperHalfPlane.jacobiOddTheta`).
- The line-bundle purity theory (Sections 6, 12, and 13) is formalized directly on `ℂ^n` with exact quasi-periodicity under `ℤ^n ⊕ ℤ^n` via `lineBundleFactor` and `IsPureOfType`.
- Four minor formula discrepancies in `ellalgebra.tex` (`arXiv:2404.08911v2`) are documented with compiling counterexamples and corrected theorems in [Formalization Notes](#formalization-notes), together with a historical note on an earlier preprint variant already corrected in v2.
- All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Andrzej Weber, *Link patterns and elliptic Hecke algebra*, `arXiv:2404.08911v2`
(`ellalgebra.tex`, DOI `10.1112/jlms.70648`, *Journal of the London
Mathematical Society*, 2026).

The four items below record minor formula discrepancies in the compiled `arXiv:2404.08911v2`
source (`ellalgebra.tex`), each verified by a compiling counterexample in
`Papers/arxiv_2404_08911/` and paired with the sharp corrected statement proved in the
formalization.

1. **Section 6, line-bundle transformation factor (`ellalgebra.tex:446–447`)**
   - **Printed statement**: With $q^{1/2} = e^{\pi i \tau}$, the $\mathbb{Z}^n \oplus \mathbb{Z}^n$
     action defining the line bundle associated to a symmetric integer matrix is printed as
     $$(k, \ell) \cdot (z, v) = \bigl(z + k + \ell \tau,\; (-1)^{\langle k, k\rangle}(-q^{1/2})^{\langle\ell, \ell\rangle} e^{-2\pi i\, \langle\ell, z\rangle} v\bigr).$$
   - **Why false**: The factor $(-q^{1/2})^{\langle\ell, \ell\rangle} = (-e^{\pi i \tau})^{\langle\ell, \ell\rangle}$
     has the opposite sign in the exponent of $q$ and fails the $\mathbb{Z}^n \oplus \mathbb{Z}^n$
     group-action cocycle law even for $n = 1$ and the $1 \times 1$ matrix $[1]$ at every
     $\tau \in \mathbb{H}$ (it also disagrees with $\vartheta(z + \tau) = -e^{-\pi i \tau - 2\pi i z}\vartheta(z)$).
   - **Counterexample**: `Papers.arxiv_2404_08911.paper_lineBundleFactor_not_cocycle` in
     [`ThetaDelta.lean`](Papers/arxiv_2404_08911/ThetaDelta.lean).
   - **Repair**: Replace $(-q^{1/2})^{\langle\ell, \ell\rangle}$ by $(-q^{-1/2})^{\langle\ell, \ell\rangle} =
     (-e^{-\pi i \tau})^{\langle\ell, \ell\rangle}$, giving a genuine $\mathbb{Z}^n \oplus \mathbb{Z}^n$
     action (`lineBundleFactor`, `lineBundleFactor_add`, `lineBundleAction_add`, and
     `jacobiOddTheta_lineBundle_transform` in [`ThetaDelta.lean`](Papers/arxiv_2404_08911/ThetaDelta.lean)).

2. **Section 10, flip relation, Equation (18) (`ellalgebra.tex:751`)**
   - **Printed statement**:
     $$s_k^\mu\, \mathfrak{C}_k^{\mu_k/\mu_{k+1}}(\mathcal{E}(\mathcal{P}^{\min}_{m,r})) = \mathfrak{C}_{m-r+k}^{\mu_k/\mu_{k+1}}(\mathcal{E}(\mathcal{P}^{\min}_{m,r})).$$
   - **Why false**: Applying $s_k^\mu$ to the left-hand side transposes $\mu_k \leftrightarrow \mu_{k+1}$
     in the parameter as well as in $\mathcal{E}(\mathcal{P}^{\min}_{m,r})$, so the right-hand
     side must carry $\mu_{k+1}/\mu_k$ (equivalently
     $\mathfrak{C}_k^{\mu_k/\mu_{k+1}}(\mathcal{E}(\mathcal{P}^{\min}_{m,r})) =
     s_k^\mu\, \mathfrak{C}_{m-r+k}^{\mu_{k+1}/\mu_k}(\mathcal{E}(\mathcal{P}^{\min}_{m,r}))$,
     matching Corollary 16.1).
   - **Counterexample**: `Papers.arxiv_2404_08911.paper_flip_eq_false` in
     [`EllipticClasses.lean`](Papers/arxiv_2404_08911/EllipticClasses.lean) (pole-free witness at $m = 4, r = 2$ on
     `normTheta UpperHalfPlane.I`).
   - **Repair**: $\mathfrak{C}_k^{\mu_k/\mu_{k+1}}(\mathcal{E}(\mathcal{P}^{\min}_{m,r})) =
     s_k^\mu\, \mathfrak{C}_{m-r+k}^{\mu_{k+1}/\mu_k}(\mathcal{E}(\mathcal{P}^{\min}_{m,r}))$,
     proved in `flip_42`, `flip_42_bar` ([`EllipticClasses.lean`](Papers/arxiv_2404_08911/EllipticClasses.lean)) and
     `flip_general_bar` ([`MainTheorems.lean`](Papers/arxiv_2404_08911/MainTheorems.lean)).

3. **Section 13, admissible node-weight difference (`ellalgebra.tex:1096`)**
   - **Printed statement**: Under the left permutation action $\mathcal{P} = w \cdot \mathcal{P}^{\min}_{m,r}$,
     the admissible parameter for $\mathfrak{C}_i^\diamond$ is printed as
     $\nu = \mathrm{v}(w(i)) - \mathrm{v}(w(i+1))$ (additive notation).
   - **Why false**: Since $w$ moves node $a$ to position $w(a)$, the node currently sitting at
     position $i$ is $w^{-1}(i)$, not $w(i)$; for any non-involutive permutation such as the
     3-cycle $w = s_1 s_2$ on $m = 3, r = 1$, $\mathrm{v}(w(i)) - \mathrm{v}(w(i+1)) \neq
     \mathrm{v}(w^{-1}(i)) - \mathrm{v}(w^{-1}(i+1))$.
   - **Counterexample**: `Papers.arxiv_2404_08911.paper_admissible_mu_inverse_false` in
     [`EllipticClasses.lean`](Papers/arxiv_2404_08911/EllipticClasses.lean).
   - **Repair**: The admissible parameter is $\mathrm{v}(w^{-1}(i)) - \mathrm{v}(w^{-1}(i+1))$,
     proved from line-bundle purity in `admissibleNu_of_ellDemazureTotal_isPureOfType`
     ([`DemazureAlgebra.lean`](Papers/arxiv_2404_08911/DemazureAlgebra.lean)) and `ellMinType_sub_rhoVec_eq_minNodeWeight`
     ([`EllipticClasses.lean`](Papers/arxiv_2404_08911/EllipticClasses.lean)).

4. **Section 19, Borel denominator $\mathcal{B}'$ (`ellalgebra.tex:1995`)**
   - **Printed statement**:
     $$\mathcal{B}' = \prod_{n > i > j \ge 1} \frac{\vartheta\bigl(\tfrac{\gamma_i}{\gamma_j} h\bigr)}{\vartheta(h)}.$$
   - **Why false**: The index inequality $n > i > j \ge 1$ is reversed relative to both Section 18
     (`ellalgebra.tex:1844`, $\mathcal{B} = \prod_{1 \le i < j \le n} \vartheta((y_i/y_j) h)/\vartheta(h)$)
     and the paper's own explicit $n = 3$ Example immediately below (`ellalgebra.tex:2009`, which
     divides by $\vartheta((\gamma_1/\gamma_2) h)$). For $n = 3$, $\gamma = (0, 1/2)$, $h = 1/4$
     (additive) and any $\tau \in \mathbb{H}$, both expressions are nonzero and exact negatives of
     one another.
   - **Counterexample**: `Papers.arxiv_2404_08911.paper_borelWeight_index_false` in
     [`WeightAndDivisors.lean`](Papers/arxiv_2404_08911/WeightAndDivisors.lean).
   - **Repair**: $\mathcal{B}' = \prod_{1 \le i < j \le n - 1}
     \vartheta((\gamma_i/\gamma_j) h)/\vartheta(h)$ (`borelEllClassWeight`, `ellWeightQuot_one_eq`,
     and `example_weight_n3` in [`WeightAndDivisors.lean`](Papers/arxiv_2404_08911/WeightAndDivisors.lean)).

### Note on Earlier Preprint Variant (`arXiv:2404.08911v1`)

In Section 9, Equation (16) (`ellalgebra.tex:647`), `arXiv:2404.08911v2` already prints the
correct twisted braid relation
$$\mathfrak{C}_i^\mu\, \mathfrak{C}_{i+1}^{\mu\nu}\, \mathfrak{C}_i^\nu = \mathfrak{C}_{i+1}^\nu\, \mathfrak{C}_i^{\mu\nu}\, \mathfrak{C}_{i+1}^\mu,$$
matching Theorem 11.1 and proved in `ellDemazure_braid` and `ellDemazureBar_braid`
([`DemazureAlgebra.lean`](Papers/arxiv_2404_08911/DemazureAlgebra.lean)). The auxiliary lemma
`Papers.arxiv_2404_08911.paper_ellbraid_eq_false` in [`DemazureAlgebra.lean`](Papers/arxiv_2404_08911/DemazureAlgebra.lean)
only refutes the earlier `arXiv:2404.08911v1` preprint variant (which printed $\mu/\nu$ in place
of $\mu\nu$) and does not represent a discrepancy in `arXiv:2404.08911v2`.
