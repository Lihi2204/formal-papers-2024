# Multivariable Pseudospectrum in $C^*$-Algebras (`arXiv:2402.15934`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multivariable pseudospectrum in $C^*$-algebras* by Alexander Cerjan, Vasile Lauric, and Terry A. Loring (`arXiv:2402.15934`, staged from `multvariable_PS.tex`).

## Source & Attribution

- **Title**: *Multivariable pseudospectrum in C⁎-algebras*
- **Author(s)**: Alexander Cerjan, Vasile Lauric, Terry A. Loring
- **Copyright**: Copyright © 2025 Alexander Cerjan, Vasile Lauric, Terry A. Loring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15934 (`arXiv:2402.15934v2`); DOI: https://doi.org/10.1016/j.jmaa.2025.129241; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, example, and operator-theoretic remark across Sections 1–8 and Appendix A of `multvariable_PS.tex` is formalized inside `namespace Papers.arxiv_2402_15934` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses.

- In Section 7 (Example 7.2), where the source proves the algebraic surface formula for $\Lambda(H_1, H_2, H_3(b))$ analytically at $b = 0$ and $b = 1$ and states $0 \le b \le 2.25$ via symbolic/numerical plots, `HemisphereSpectrum.lean` proves both the paper's explicit $b = 1$ calculus argument from Appendix A and an algebraic proof of the surface formula valid for all $b \ge 0$ (`cliffordSpectrum_hemisphereTuple_of_nonneg`).
- Figures 6.1, 6.2, 7.1, and 7.2 in the paper are numerical contour/surface plots illustrating the exact analytical formulas proved in Sections 6 and 7; all underlying closed-form pseudospectrum, spectrum, and zero-locus equations are proved analytically in `TwoProjections.lean` and `HemisphereSpectrum.lean`.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv-2402.15934.lean` | Umbrella | Re-exports all modules in `namespace Papers.arxiv_2402_15934`. |
| `Papers/arxiv-2402.15934/CliffordLocalizer.lean` | Sections 1–2 | Pauli matrices $\sigma_x, \sigma_y, \sigma_z$; Clifford representations `IsCliffordRep` and canonical $2^{\lfloor d/2 \rfloor} \times 2^{\lfloor d/2 \rfloor}$ family `stdGamma`; spectral localizer $L_{\boldsymbol{\lambda}}(\mathbb{A})$ and Clifford spectrum $\Lambda(\mathbb{A})$; unital $*$-homomorphism inclusion/equality (Theorem 2.1), spectral permanence, and unitary conjugation invariance (Corollary 2.2). |
| `Papers/arxiv-2402.15934/CliffordSpectrum.lean` | Section 2 | Clifford representation independence of localizer invertibility and spectral moduli (Lemma 2.3); $O(d)$ orthogonal action on Hermitian tuples and $O(d)$ symmetry of $\Lambda(\mathbb{A})$ (Lemma 2.4, Theorem 2.5). |
| `Papers/arxiv-2402.15934/EssentialCliffordSpectrum.lean` | Sections 1–2 | Amplification equivalence $M_n(\mathcal{B}(H)) \simeq \mathcal{B}(H^{\oplus n})$, Hilbert-space operator localizer, essential Clifford spectrum $\Lambda^{\mathrm{e}}(\mathbb{A})$, Calkin-algebra characterization, compact perturbation invariance, and unitary invariance (Corollary 2.2). |
| `Papers/arxiv-2402.15934/CommutingSpectrum.lean` | Section 3 | Dimension-$2$ Clifford spectrum via $\sigma(A_1 + i A_2)$ and bilateral shift circle example $\Lambda = S^1$; Gelfand and ideal joint spectra; equality $\Lambda(\mathbb{A}) = \sigma_{\mathrm{joint}}(\mathbb{A})$ for pairwise commuting Hermitian elements (Lemma 3.1); realization of every compact nonempty $X \subseteq \mathbb{R}^d$ on separable Hilbert space $\ell^2(\mathbb{N})$ (Example 3.2). |
| `Papers/arxiv-2402.15934/CommutingBlockMatrix.lean` | Section 3 | Block-commuting localizer square-sum identity and product inclusion (Theorem 3.3); scalar coordinate product formula $\Lambda(A_1, \dots, A_{d-1}, \alpha I) = \Lambda(A_1, \dots, A_{d-1}) \times \{\alpha\}$ and Calkin corollaries (Theorem 3.4); finiteness, nonemptiness, and cardinality bound $1 \le |\Lambda(A_1, A_2, A_3)| \le n$ for $n \times n$ Hermitian matrices with $A_1$ commuting with $A_2, A_3$ (Theorem 3.5). |
| `Papers/arxiv-2402.15934/Pseudospectrum.lean` | Sections 4–5 | Smallest singular value $s_{\min}(T)$ on Hilbert spaces: invertible formula $\|T^{-1}\|^{-1}$ (Lemma 4.1), normal spectral minimum (Lemma 4.2), $1$-Lipschitz bound (Lemma 4.4), self-adjoint invertibility criterion (Remark 4.5), supermultiplicativity (Lemma 4.6), unilateral shift examples, and modulus formula $s_{\min}(T) = s_{\min}(\lvert T\rvert) = \sqrt{s_{\min}(T^*T)}$ (Lemma 4.7); $C^*$-algebraic Clifford pseudospectrum $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A})$ (Definition 4.3), Lipschitz and asymptotic bounds (Theorem 4.8), compactness of $\Lambda(\mathbb{A})$ (Corollary 4.9); quadratic localizer $Q_{\boldsymbol{\lambda}}(\mathbb{A})$, quadratic pseudospectrum $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A})$, commutator bound, and $O(d)$ symmetry (Lemma 5.1, Theorem 5.2). |
| `Papers/arxiv-2402.15934/TwoProjections.lean` | Section 6 | Closed-form quadratic and Clifford pseudospectra for $2 \times 2$ order-two unitaries $(U, V_z)$ on $[-1, 1]$ (Lemma 6.1); universal $C^*$-algebra $C^*(\mathbb{Z}_2 * \mathbb{Z}_2) \subseteq C([-1, 1], M_2(\mathbb{C}))$ and universal pair $(U, V)$; exact distance formula for $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(U, V)$, piecewise formula for $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(U, V)$, four-corner quadratic spectrum, and cross Clifford spectrum (Theorem 6.2). |
| `Papers/arxiv-2402.15934/Hemisphere.lean` | Section 7 | Pauli sphere $\Lambda(\sigma_x, \sigma_y, \sigma_z) = S^2$; Toeplitz-type tridiagonal operators $H_1, H_2, H_3(b)$ on $\ell^2(\mathbb{N})$; unilateral shift spectrum $\overline{\mathbb{D}}$ and essential spectrum $S^1$; essential Clifford spectrum $\Lambda^{\mathrm{e}}(H_1, H_2, H_3(b)) = \mathbb{T} \times \{0\}$ (Lemma 7.1); $O(3)$ planar rotational symmetry, interleaved tridiagonal localizer, and self-adjoint Fredholm kernel reduction. |
| `Papers/arxiv-2402.15934/HemisphereSpectrum.lean` | Section 7 & Appendix A | Transfer matrix $M$, initial vector $v_0$, and $\ell^2$ eigenvalue criterion; $b = 1$ polynomials $e(x, z)$, $f(x, z)$, $\partial_z f > 0$, and Appendix A curve function $f_e(z)$ on $[0, 1]$, $(-\infty, 0]$, and $[1, \infty)$; complete proof of the quintic surface characterization of $\Lambda(H_1, H_2, H_3(b))$ for all $b \ge 0$ (Example 7.2). |
| `Papers/arxiv-2402.15934/MomentumPosition.lean` | Section 8 | Symmetric commutator lower bound $\lvert\langle i[A, B]v, v\rangle\rvert \le \|Av\|^2 + \|Bv\|^2$ (Lemma 8.1); unbounded momentum and position operators $P = -i\frac{d}{dx}$ and $(Qf)(x) = x f(x)$ on Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C}) \subseteq L^2(\mathbb{R})$; unitary translation and modulation symmetries, coherent Gaussian wavepackets, $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) = 0$, and $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) = 1$ (Theorem 8.2). |

## Formalization Notes

**Paper**: Alexander Cerjan, Vasile Lauric, and Terry A. Loring, *Multivariable pseudospectrum in $C^*$-algebras*, `arXiv:2402.15934` (DOI: https://doi.org/10.1016/j.jmaa.2025.129241).
