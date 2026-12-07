# Zeta Functions of Certain Quadratic Orders (`arXiv:2402.08007v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Zeta functions of certain quadratic orders*
- **Author(s)**: Malors Espinosa
- **Copyright**: Copyright © 2023 Malors Espinosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08007 (`arXiv:2402.08007v1`); DOI: https://doi.org/10.1016/j.jnt.2023.06.002; Journal of Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, and theorems in Sections 1–5 of `arXiv:2402.08007v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms (`sorry`-free).

## Canonical Carriers & Conventions

- **Section 2 (`Proposition polynomial`, Yun 2013 Theorem 2.5)**: Yun's rationality, integrality, degree-$2n$, and functional equation theorem for monogenic $\mathcal{O}_K$-orders in finite products $\prod_i L_i$ of nonarchimedean local fields (`PaperLib/RingTheory/EtaleOrder/MonogenicZeta.lean`) is bridged to `Papers.arxiv_2402_08007` (`MonogenicBridge.lean`), identifying Yun's polynomial `EtaleOrder.monogenicZetaPoly` with the paper's explicit $R_n$, $U_n$, and $S_n$.
- **Canonical carriers**: Nonsplit extensions use `IsNonarchimedeanLocalField K` / `L` with `ValuativeExtension K L` and `[Module.finrank K L = 2]`; split orders use `𝒪[K] × 𝒪[K] ⊆ K × K` (and `Fin 2 → K`); orders use `TauCeti.IntegralOrder.IsOrder` and `Subalgebra.IsEtaleOrder`.
- **Remark `isomorphictodual` notation note**: In `main.tex:224`, the dual-module zeta sum over finite-index $\mathcal{O}$-submodules $I \subseteq \check{\mathcal{O}}$ writes $[\mathcal{O} : I]^{-s}$ where $[\check{\mathcal{O}} : I]^{-s}$ is intended so that $\check{\mathcal{O}} \simeq_{\mathcal{O}} \mathcal{O}$ yields $\zeta_{\mathcal{O}, \check{\mathcal{O}}}(s) = \zeta_{\mathcal{O}}(s)$ (`Submodule.submoduleZeta Λ Λ_dual s = Ideal.idealZeta Λ s`).

## Formalization Notes

1. **Split dual-order map values (`main.tex:335–339`, Section 3, `arXiv:2402.08007v1`)**:
   - **Source statement**: For $\mathcal{O}_L = \mathcal{O}_K \times \mathcal{O}_K = \mathcal{O}_K[\Delta]$ with $\Delta = (\Delta_1, \Delta_2)$ and $\Delta^2 = \tau_\Delta \Delta - \delta_\Delta$, the dual order $\check{\mathcal{O}}_n = \mathcal{O}_K v + \mathcal{O}_K w$ (where $v = (\Delta_2 - \Delta_1)^{-1}(\Delta_2, -\Delta_1)$ and $w = p^{-n}(\Delta_2 - \Delta_1)^{-1}(1, -1)$) is described as having an $\mathcal{O}_n$-module isomorphism $R : \check{\mathcal{O}}_n \to \mathcal{O}_n$ characterized by $R(v) = p^{2n}\delta_\Delta$ and $R(w) = p^n\Delta$.
   - **Observation & counterexample**: The displayed image values carry an extraneous factor of $p^n \Delta$: for every $n \ge 1$ and every rank-2 $\mathcal{O}_K$-power basis $\{1, \Delta\}$ of $\mathcal{O}_K \times \mathcal{O}_K$, the unique $\mathcal{O}_n$-linear map $R : \check{\mathcal{O}}_n \to \mathcal{O}_n$ sending $v \mapsto p^{2n}\delta_\Delta$ and $w \mapsto p^n\Delta$ equals $(p^n \Delta) \cdot \widetilde{R}$ for the true isomorphism $\widetilde{R}$, so its image lies in $(p^n \Delta)\mathcal{O}_n \subsetneq \mathcal{O}_n$ (omitting $1 \in \mathcal{O}_n$) and it fails to be surjective. At $n = 0$, it also fails bijectivity whenever $\delta_\Delta = \Delta_1 \Delta_2$ is not a unit in $\mathcal{O}_K$ (for example $\Delta = (1, 0)$). Formalized as `Papers.arxiv_2402_08007.not_surjective_splitDualPaperHom_of_pos` (general $K$, all rank-2 power bases, all $n \ge 1$) and `Papers.arxiv_2402_08007.not_surjective_splitDualPaperHom_padicThree` ($K = \mathbb{Q}_3$, $p = 3$, $\Delta = (1, 0)$, $n = 1$) in [`QuadraticExamples.lean`](Papers/arxiv_2402_08007/QuadraticExamples.lean).
   - **Repaired formalization**: `Papers.arxiv_2402_08007.splitDualOrderEquiv` constructs the explicit $\mathcal{O}_n$-linear isomorphism $\check{\mathcal{O}}_n \simeq_{\mathcal{O}_n} \mathcal{O}_n$ on the canonical dual module `Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)` via multiplication by $p^n(\Delta_2 - \Delta_1)(1, -1)$ in $K \times K$, sending $v \mapsto p^n\tau_\Delta - p^n\Delta$ (`splitDualOrderEquiv_apply_vecV`) and $w \mapsto 1$ (`splitDualOrderEquiv_apply_vecW`), and recovering the source expressions under the action of $p^n\Delta$ (`splitDualOrderEquiv_apply_gen_smul_vecV`, `splitDualOrderEquiv_apply_gen_smul_vecW`).

2. **Sign of exponent in quotient index formula (`main.tex:730–735`, Section 4, Proposition 9, `arXiv:2402.08007v1`)**:
   - **Source statement**: For a principal ideal $I \in \mathfrak{P}_n$, the proposition displays $[\mathcal{O}_n : I] = q^{-c(\varepsilon(I))}$.
   - **Observation & counterexample**: The exponent has the opposite sign: since $I \subseteq \mathcal{O}_n$ has finite positive integer index $|\mathcal{O}_n / I| = q^{c(\varepsilon(I))} \ge 1$, the identity is $[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}$ (so that $[\mathcal{O}_n : I]^{-s} = q^{-c(\varepsilon(I)) s}$, matching `main.tex:892–915`; the intermediate display at `main.tex:743` likewise places $q^{c(\omega)}$ in the denominator while omitting the factor $s$ in the exponent). Formalized as `Papers.arxiv_2402_08007.contribution_sign_typo_counterexample_padic_three` in [`PrincipalTypes.lean`](Papers/arxiv_2402_08007/PrincipalTypes.lean), taking $K = \mathbb{Q}_3$, $n = 0$, $\mathcal{O}_0 = \mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3}$, and $I = (3, 1)\mathcal{O}_0$, which has $\varepsilon(I) = (1, 0)$ and $c(\varepsilon(I)) = 1$, giving $[\mathcal{O}_0 : I] = 3 \ne 3^{-1}$.
   - **Repaired formalization**: `Papers.arxiv_2402_08007.nonsplit_natCard_quotient_eq_pow_typeContribution` and `Papers.arxiv_2402_08007.split_natCard_quotient_eq_pow_typeContribution` establish $[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}$, and `Papers.arxiv_2402_08007.nonsplit_cpow_quotient_inv_eq` / `Papers.arxiv_2402_08007.split_cpow_quotient_inv_eq` establish $[\mathcal{O}_n : I]^{-s} = q^{-c(\varepsilon(I)) s}$ in [`PrincipalTypes.lean`](Papers/arxiv_2402_08007/PrincipalTypes.lean).

## Module Map

### Paper Modules (`Papers/arxiv-2402.08007/`)

| Module | Sections Covered | Key Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2402_08007`](Papers/arxiv_2402_08007/) | Sections 1–5 | Umbrella export of all formalization modules |
| [`OrderZeta.lean`](Papers/arxiv_2402_08007/OrderZeta.lean) | Sections 2–3 | Principal/nonprincipal decomposition of `Ideal.idealZeta`, `IsMonogenicOrder`, `mainOrder`, power bases, `quadTrace`, `quadNorm` |
| [`IdealRankQuotient.lean`](Papers/arxiv_2402_08007/IdealRankQuotient.lean) | Section 3 | Rank-2 ideal finiteness criterion, index scaling `[O_n : O_{n+1}] = q` and `[O_n : pI] = q^2 [O_n : I]`, `mainOrderQuotientCondEquiv` |
| [`ModulesUnits.lean`](Papers/arxiv_2402_08007/ModulesUnits.lean) | Section 3 | Intermediate $\mathcal{O}_n$-modules (`intermediate_submodule_eq_mainOrder`), conductors (`conductorSubmodule_mainOrder`), unit criteria |
| [`Representatives.lean`](Papers/arxiv_2402_08007/Representatives.lean) | Section 3 | Element types (`nonsplitElemType`, `splitElemType`), minimal representatives (`repsexist`), structure theorem $I = x \mathcal{O}_i$ |
| [`TravelingMap.lean`](Papers/arxiv_2402_08007/TravelingMap.lean) | Sections 3–4 | `travelingIdeal`, bijections onto nonprincipal ideals (`nonsplitTravelingEquiv`, `splitTravelingEquiv`), nonprincipal zeta step |
| [`UnitIndex.lean`](Papers/arxiv_2402_08007/UnitIndex.lean) | Section 5 | Conductor unit quotient formula, explicit indices $q^n$, $(q+1)q^{n-1}$, and $(q-1)q^{n-1}$ (`unitSubgroupIndex_*`) |
| [`Polynomials.lean`](Papers/arxiv_2402_08007/Polynomials.lean) | Sections 1, 2, 5 | Explicit integer polynomials `ramifiedPoly` ($R_n$), `unramifiedPoly` ($U_n$), `splitPoly` ($S_n$), functional equations, recurrence solvers |
| [`PrincipalTypes.lean`](Papers/arxiv_2402_08007/PrincipalTypes.lean) | Section 4 | Principal generators $R(I)$, ideal types $\varepsilon(I)$, low/high thresholds, repaired `[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}` + $\mathbb{Q}_3^2$ counterexample |
| [`PrincipalZeta.lean`](Papers/arxiv_2402_08007/PrincipalZeta.lean) | Section 4 | High absorption, low-ideal linear types $d e$ and $(d, d)$, orbit bijections $\mathcal{O}_n^{[\omega]} / \mathcal{O}_n^\times \simeq X_\omega$ |
| [`PrincipalExpansion.lean`](Papers/arxiv_2402_08007/PrincipalExpansion.lean) | Section 4 | Equivariant bijections (`nonsplitHighEquiv`, `splitHighEquiv`, `nonsplitLowEquiv`, `splitLowEquiv`), principal-part expansion, unconditional recurrence |
| [`QuadraticExamples.lean`](Papers/arxiv_2402_08007/QuadraticExamples.lean) | Sections 3, 5 | Repaired split dual-order isomorphism (`splitDualOrderEquiv` on `Subalgebra.dualOrderSubmodule`) + counterexample, `IsOrder`/`IsEtaleOrder`, $\mathbb{Q}_3(\sqrt{3})$, $\mathbb{Q}_3(\sqrt{-1})$, $\mathbb{Z}_3^2$ witnesses |
| [`RecurrenceSolution.lean`](Papers/arxiv_2402_08007/RecurrenceSolution.lean) | Sections 1, 5 | Initial conditions $\zeta_0(s) = V(s)^{-1}$, quadratic ramification dichotomy, explicit $R_n, U_n, S_n$ solutions, $\mathbb{Q}_3$ evaluations |
| [`MonogenicBridge.lean`](Papers/arxiv_2402_08007/MonogenicBridge.lean) | Sections 1, 2, 5 | Bridges to Yun's self-duality & rationality theorem, $[\mathcal{O}_0 : \mathcal{O}_n] = q^n$, `EtaleOrder.monogenicZetaPoly` = $R_n / U_n / S_n$ |

### Supporting Library Modules (`PaperLib/RingTheory/EtaleOrder/`)

- [`FiniteTateKernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/FiniteTateKernel.lean): DVR quotient unit/shell cardinalities, truncated valuations, and finite Tate kernels.
- [`TateFourier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/TateFourier.lean): Primitive additive characters on finite local ring quotients and finite Tate Fourier transforms.
- [`CosetDirichlet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/CosetDirichlet.lean): Principal unit coset Dirichlet series evaluation via finite Tate kernels.
- [`ProductOrderDuality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/ProductOrderDuality.lean): Submodule/ideal zeta functions, $\mathcal{O}_L = \prod_i \mathcal{O}_{L_i}$ as integral closure, unit-generator theorem, and invariant-factor quotient duality.
- [`MonogenicDuality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/MonogenicDuality.lean): Top power-basis functional, self-duality of $\mathcal{O}_K[\Delta]$, conductor duality, and rescaled self-duality $\check{\Lambda} \simeq_\Lambda \Lambda$ with $\zeta_{\Lambda, \check{\Lambda}}(s) = \zeta_\Lambda(s)$.
- [`LatticeHomothety.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/LatticeHomothety.lean): Signed relative lattice index exponents, finiteness of $L^\times$-homothety classes, and orbit parametrization on homothety fibers.
- [`HomothetyZeta.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/HomothetyZeta.lean): Laurent polynomial evaluations on homothety fibers and local/global Fourier functional equations.
- [`MonogenicZeta.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/MonogenicZeta.lean): Unconditional proof of Yun's rationality, integrality, degree-$2n$, and functional equation theorem for monogenic orders.

## Intended-Domain Non-Vacuity

All three quadratic extension types over $K = \mathbb{Q}_3$ ($q = 3$) are instantiated unconditionally in [`QuadraticExamples.lean`](Papers/arxiv_2402_08007/QuadraticExamples.lean), [`RecurrenceSolution.lean`](Papers/arxiv_2402_08007/RecurrenceSolution.lean), and [`MonogenicBridge.lean`](Papers/arxiv_2402_08007/MonogenicBridge.lean):
- **Ramified**: `PadicThreeRamified` $= \mathbb{Q}_3(\sqrt{3})$ ($e = 2, f = 1$), yielding $(1 - 3^{-s})\zeta_n(s) = R_n(3^{-s})$ (`padicThreeRamified_orderZeta_solution`).
- **Unramified**: `PadicThreeUnramified` $= \mathbb{Q}_3(\sqrt{-1})$ ($e = 1, f = 2$), yielding $(1 - 3^{-2s})\zeta_n(s) = U_n(3^{-s})$ (`padicThreeUnramified_orderZeta_solution`).
- **Split**: $\mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3} \subseteq \mathbb{Q}_3 \times \mathbb{Q}_3$, yielding $(1 - 3^{-s})^2\zeta_n(s) = S_n(3^{-s})$ (`padicThreeSplit_orderZeta_solution`).
