# The Monomial Expansion Formula for Hall--Littlewood $P$-Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aritra Bhattacharya, *The monomial expansion formula for Hall-Littlewood $P$-polynomials* (`arXiv:2407.14652`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The monomial expansion formula for Hall-Littlewood $P$-polynomials*
- **Author(s)**: Aritra Bhattacharya
- **Copyright**: Copyright © 2024 Aritra Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14652 (`arXiv:2407.14652v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All compiled definitions, lemmas, propositions, theorems, and corollaries in Sections 1--7 of `arXiv:2407.14652` (`Klostermann_arxiv.tex`), together with the key worked examples from Sections 4, 5, and 7 (including the $n = 3$, $\lambda = (2, 1, 0)$ computation of $\Psi_T$, $\psi_T$, and the coefficient of $X_1 X_2 X_3$ in $P_{(2,1,0)}(t)$, as well as the non-multiplicativity counterexample for $\Psi_T$). Section 8 consists of additional worked example tables for $\lambda = (3, 2, 0)$ illustrating the Section 6--7 recursions and is not separately tabulated.
- **Canonical carriers**: Results are stated directly on canonical carriers (`Equiv.Perm (Fin n)` with `TauCeti.permCoxeterSystem`, `CoxeterSystem.parabolic`, `CoxeterSystem.BruhatLE`, `YoungDiagram`, `TauCeti.BoundedSSYT`, `TauCeti.hallLittlewoodP`, `LaurentPolynomial ℤ`, `FractionRing (LaurentPolynomial ℤ)`, `AddMonoidAlgebra`, and `MvPolynomial`).
- **Source statement notes**: Two statement discrepancies in Section 3 (commutation of $T_w$ with $X^\mu$ for non-dominant $\mu$, and the integral equality $\mathbf{1}_0 H \mathbf{1}_0 = Z(H)\mathbf{1}_0$ over $\mathbb{Z}[t^{\pm 1}]$ prior to inverting $W_0(t)$) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Structure

### Paper Modules (`Papers.arxiv_2407_14652`)

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Entrypoint | `Papers/arxiv_2407_14652.lean` | Exports all paper modules |
| §2.5--2.6, §4.1--4.2, §6.1--6.2 | `Papers/arxiv_2407_14652/Tableaux.lean` | Dominant and fundamental weights, `YoungDiagram` column decompositions, columns $B(\varpi_\ell)$, semistandard fillings, highest-weight tableaux $T^0_\lambda$, signs $\sigma^j_C$, and content-preserving equivalence with `TauCeti.BoundedSSYT` |
| §2 | `Papers/arxiv_2407_14652/SymmetricGroup.lean` | Positive roots, inversion sets, parabolic subgroups $S_{n, \mu}$ and minimal coset representatives $S_n^\mu$, Grassmannian representatives $u_I$, left action of $s_j$ on $u_E$, and the tableau criterion for Bruhat order |
| §4.3--4.5 | `Papers/arxiv_2407_14652/KlostermannRecursions.lean` | Horizontal strips, Macdonald's factors $\psi_{\lambda/\mu}$ and $\psi_T \in \mathbb{Z}[t]$, box-by-box and column-by-column factorizations, Klostermann's two-column recursions, uniqueness by descent induction, and $n = 3$ examples |
| §3, §4.1 | `Papers/arxiv_2407_14652/AffineHecke.lean` | Finite and affine Hecke algebras of type $\mathrm{GL}_n$ over $\mathbb{Z}[t^{\pm 1}]$ and $\mathbb{Z}(t^{\pm 1})$, symmetrizers $\mathbf{1}_0$, $\mathbf{1}_\lambda$, $\mathbf{1}^\lambda$, Poincaré polynomials $W_0(t)$ and $W_\lambda(t)$, Lusztig relations, PBW basis, integral and localized Satake isomorphisms (with counterexamples and sharp repairs), and the AHA definition of $P_\lambda(t)$ bridged to `TauCeti.hallLittlewoodP` |
| §5 | `Papers/arxiv_2407_14652/AhaLift.lean` | Parabolic expansions in $H_n$ relative to $H_{n, \varpi_\ell}$, Bruhat support of $(T_{w^{-1}})^{-1}$, semistandardness vanishing criterion, recursive construction of $\Psi_T$, the lift $\mathbf{1}_0 X^\lambda = \sum_{T \in B(\lambda)} X^T \Psi_T$, and the full $n = 3$, $\lambda = (2, 1, 0)$ calculation |
| §1, §6 | `Papers/arxiv_2407_14652/PsiRecursions.lean` | Highest-weight initial conditions for $\Psi_{T^0_\lambda}$, Introduction Theorem, one-column recursions, fundamental commutation lemma for $t T_j^{-1}$ and $T_j$, two-column recursions, and the general $r$-column recursion for $\Psi_T$ |
| §4.3, §7 | `Papers/arxiv_2407_14652/MacdonaldFormula.lean` | Rational projections $\widetilde{\psi}_T \in \mathbb{Z}(t^{\pm 1})$, adjacent-column product factorization and two-column recursions for $\widetilde{\psi}_T$, non-multiplicativity counterexample for $\Psi_T$, equality $\widetilde{\psi}_T = \psi_T$, and Macdonald's monomial expansion formula for `TauCeti.hallLittlewoodP` |

### Reusable `PaperLib` Modules

| Lean Module | Contents |
| :--- | :--- |
| `PaperLib/GroupTheory/Coxeter/TableauCriterion.lean` | Grassmannian minimal coset representatives and the tableau criterion for strong Bruhat order on $S_n$ |
| `PaperLib/RepresentationTheory/HeckeAlgebra/FiniteGL.lean` | Finite Hecke algebra of type $\mathrm{GL}_n$ in the $t$-quadratic convention, parabolic subalgebras, symmetrizers, and Bruhat support of $(T_{w^{-1}})^{-1}$ |
| `PaperLib/RepresentationTheory/HeckeAlgebra/AffineGL.lean` | Affine Hecke algebra of type $\mathrm{GL}_n$, PBW basis, Demazure--Lusztig operators, and commutation relations |
| `PaperLib/RepresentationTheory/HeckeAlgebra/SatakeGL.lean` | Bernstein center, integral and localized Satake isomorphisms, and Hall--Littlewood polynomial bridge for the type $\mathrm{GL}_n$ affine Hecke algebra |

## Main Formalized Results

All paper declarations live in `namespace Papers.arxiv_2407_14652`:

- `intro_theorem_Psi` (§1 Introduction Theorem) and `oneZero_mul_Xpow_eq_sum_Psi` / `oneZero_mul_Xpow_eq_sum_boundedSSYT` (§5.2): $\mathbf{1}_0 X^\lambda = \sum_{T \in B(\lambda)} X^T \Psi_T$ with $\Psi_T = 0$ outside semistandard tableaux and $\Psi_{T^0_\lambda} = \mathbf{1}_\lambda$.
- `theorem_Psirecrcols` (§6.2, §6.6): the $r$-column recursion for $\Psi_T$ in the finite Hecke algebra $H_n$.
- `theorem_tildepsimainthm` (§7): adjacent-column product factorization $\widetilde{\psi}_T = \prod_{j=1}^{r-1} \widetilde{\psi}_{C_{j+1} \otimes C_j}$ and two-column recursion for $\widetilde{\psi}_T$.
- `tildePsi_eq_psiFilling` and `tildePsi_mem_range_polyToRatT` (§7): equality $\widetilde{\psi}_T = \psi_T$ for all partition-shaped fillings and polynomial integrality $\widetilde{\psi}_T \in \mathbb{Z}[t]$.
- `macdonald_formula_hallLittlewoodP` (§4.3, §7): Macdonald's monomial expansion formula
  $$P_\mu(X_0, \dots, X_{n-1}; t) = \sum_{T \in \mathrm{BoundedSSYT}(n, \mu)} \psi_T(t) \, X^T$$
  on canonical `TauCeti.hallLittlewoodP R n μ t` for every commutative ring `R`, parameter `t : R`, and Young diagram `μ` with `μ.colLen 0 ≤ n`.
- `example_hallLittlewoodP_n3_210_coeff_111` (§4.3): concrete evaluation at $n = 3$, $\lambda = (2, 1, 0)$ confirming the coefficient of $X_0 X_1 X_2$ in `TauCeti.hallLittlewoodP (Polynomial ℤ) 3 μ Polynomial.X` is $(1 - t) + (1 - t^2)$.

## Formalization Notes

### Source Statement Notes (`arXiv:2407.14652v1`)

All line references below refer to the compiled LaTeX source `Klostermann_arxiv.tex` (`arXiv:2407.14652v1`, submitted 2024-07-19).

### 1. Commutation of $T_w$ and $X^\mu$ for Non-Dominant Weights

- **Source location**: Section 3.3, Corollary 3.3 (`Klostermann_arxiv.tex:654-660`).
- **Discrepancy**: The corollary states that for arbitrary $\mu \in \mathbb{Z}^n$ and $w \in S_n$ satisfying $w \mu = \mu$, one has $T_w X^\mu = X^\mu T_w$, with the proof asserting that the stabilizer $S_{n, \mu}$ is generated by $\{s_i \mid s_i \in S_{n, \mu},\, i \in [n-1]\}$. While this generation property holds for dominant weights $\mu \in (\mathbb{Z}^n)_+$ (where $S_{n, \mu}$ is a standard parabolic subgroup), it does not hold for arbitrary non-dominant $\mu \in \mathbb{Z}^n$, and neither does the commutation $T_w X^\mu = X^\mu T_w$.
- **Compiling Lean counterexample**: `Papers.arxiv_2407_14652.counterexample_TwXmucommutesifwfixesmu` in `Papers/arxiv_2407_14652/AffineHecke.lean`. For $n = 3$, $\mu = (1, 0, 1) \in \mathbb{Z}^3$, and $w = s_1 s_2 s_1 = (1, 3) \in S_3$, we have $w \mu = \mu$, yet $T_w X^\mu \ne X^\mu T_w$ in the affine Hecke algebra $H$ over $\mathbb{Z}[t^{\pm 1}]$ (the PBW coefficient of $X^{(1, 0, 1)} T_{s_1 s_2}$ in $T_w X^\mu - X^\mu T_w$ equals $1 - t \ne 0$).
- **Repaired statements**:
  - `Papers.arxiv_2407_14652.Tw_mul_Xpow_of_antitone`: $T_w X^\mu = X^\mu T_w$ holds for every dominant weight $\mu \in (\mathbb{Z}^n)_+$ and every $w \in S_{n, \mu}$ (which covers every downstream application in the paper, namely $\mu = \varpi_k, \varpi_n, \varpi_\ell$).
  - `Papers.arxiv_2407_14652.Tw_mul_Xpow_of_mem_parabolic`: more generally, $T_w X^\mu = X^\mu T_w$ holds for arbitrary $\mu \in \mathbb{Z}^n$ whenever $w$ lies in the standard parabolic subgroup generated by $\{s_i \mid (\mu, \alpha_i) = 0\}$.

### 2. Integral Satake Equality $\mathbf{1}_0 H \mathbf{1}_0 = Z(H)\mathbf{1}_0$ over $\mathbb{Z}[t^{\pm 1}]$

- **Source location**: Section 3.4, Theorem 3.7 (Satake Isomorphism Theorem, `Klostermann_arxiv.tex:716-718`, citing Nelsen--Ram, Theorems 1.4 and 2.4).
- **Discrepancy**: Working over the integral Laurent ring $\mathbb{Z}[t^{\pm 1}]$, the theorem states that
  $$\mathbf{1}_0 H \mathbf{1}_0 = Z(H)\mathbf{1}_0 = \mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n}\mathbf{1}_0 \cong \mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n} = Z(H).$$
  Over $\mathbb{Z}[t^{\pm 1}]$, the identifications $Z(H) = \mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n}$ and $Z(H)\mathbf{1}_0 \cong Z(H)$, together with the inclusion $\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H)\mathbf{1}_0$, all hold. However, because $\mathbf{1}_0^2 = W_0(t)\mathbf{1}_0$ and the Poincaré polynomial $W_0(t)$ is not a unit in $\mathbb{Z}[t^{\pm 1}]$ for $n \ge 2$, the inclusion $\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H)\mathbf{1}_0$ is strict over $\mathbb{Z}[t^{\pm 1}]$: in particular, $\mathbf{1}_0 = 1 \cdot \mathbf{1}_0 \in Z(H)\mathbf{1}_0 \setminus \mathbf{1}_0 H \mathbf{1}_0$. In the cited work of Nelsen and Ram, the spherical idempotent is normalized by $W_0(t)^{-1}$, requiring $W_0(t)$ to be invertible (for example, over $\mathbb{Z}(t^{\pm 1})$).
- **Compiling Lean counterexample**: `Papers.arxiv_2407_14652.counterexample_satake_over_laurentZ` in `Papers/arxiv_2407_14652/AffineHecke.lean`. For $n = 2$, $\mathbf{1}_0 \in Z(H)\mathbf{1}_0$, yet no $h \in H$ satisfies $\mathbf{1}_0 h \mathbf{1}_0 = \mathbf{1}_0$ (proved by evaluating the polynomial projection at $t = -1$, $X_1 = 1$, $X_2 = -1$, where $1 + t = 0$).
- **Repaired statements**:
  - `Papers.arxiv_2407_14652.satake_integral_inclusion_and_center`: over $\mathbb{Z}[t^{\pm 1}]$, $Z(H) = \mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n} \cong Z(H)\mathbf{1}_0$ and $\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H)\mathbf{1}_0$ (with `HeckeAlgebra.AffineGL.oneZero_mul_ofLaurent_mul_oneZero_of_mem_symmetric` showing $W_0(t) \cdot Z(H)\mathbf{1}_0 \subseteq \mathbf{1}_0 H \mathbf{1}_0$).
  - `Papers.arxiv_2407_14652.satake_isomorphism_over_ratT`: over $\mathbb{Z}(t^{\pm 1})$ (and more generally over any base ring in which $W_0(t)$ is invertible, via `HeckeAlgebra.AffineGL.satakeAlgEquiv`), the full equality $\mathbf{1}_0 H \mathbf{1}_0 = Z(H)\mathbf{1}_0 \cong Z(H)$ holds.
