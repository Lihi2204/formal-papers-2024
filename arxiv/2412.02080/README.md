# Lower Bounds for Negative Moments of Dirichlet $L$-Functions to a Fixed Modulus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng Gao, *"Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus"* (`arXiv:2412.02080v1`, 2024).

## Source & Attribution

- **Title**: *Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*
- **Author(s)**: Peng Gao
- **Copyright**: Copyright © 2024 Peng Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02080 (`arXiv:2412.02080v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `arXiv:2412.02080v1` are formalized inside `namespace Papers.arxiv_2412_02080` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` pillars:

- As in Theorem 1.1 of `arXiv:2412.02080v1`, the real-valued negative moment lower bound `Papers.arxiv_2412_02080.thmlowerbound` takes as an explicit hypothesis the central non-vanishing condition `∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0` for the prime modulus `q` (an open consequence of Chowla's / Generalized Riemann Hypothesis non-vanishing conjectures needed for finite real negative powers $|L(\frac{1}{2}, \chi)|^{2k}$ with $k < 0$).
- Formalizing the author's immediately following remark interpreting $0^{2k} = +\infty$ for $k < 0$, `Papers.arxiv_2412_02080.thmlowerbound_ennreal` establishes the corresponding extended-real (`ℝ≥0∞`) lower bound unconditionally for all sufficiently large primes `q` without assuming central non-vanishing.
- Propositions 2.2 (`prop4`), 2.3 (`prop5`), and 2.4 (`prop6`), together with their simultaneous parameter selection (`exists_params_prop4_prop5_prop6`) and the underlying prime-modulus twisted second moment asymptotic (`DirichletCharacter.exists_twisted_second_moment_asymptotic`), hold unconditionally under standard Lean axioms.

## Module Map

### Paper Modules (`Papers/arxiv_2412_02080/`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_02080/Setup.lean` | Iterated even sequence `ell`, cutoff `Rparam`, prime blocks `primeSet`, prime Dirichlet polynomials `polyP` and `polyQ`, truncated exponential products `curlyN` and `curlyM`, positivity and reciprocal-product bounds, and the three-factor Hölder lower-bounds-principle reduction `thmlowerbound_of_props`. |
| `Papers/arxiv_2412_02080/BlockProd.lean` | Multiplicative factorial weight `wWeight`, block indicator `blockInd`, finite prime-block supports `blockSupport` and `powerSupport`, short Dirichlet-polynomial character orthogonality, large-argument `truncExp` bounds, and diagonal Euler-product bounds for `diagWeight`. |
| `Papers/arxiv_2412_02080/Prop4.lean` | Prime-block Mertens reciprocal-sum bounds (`mertensBlockErr`), short polynomial length estimates, and Proposition 2.2 (`prop4_of_params`, `prop4`). |
| `Papers/arxiv_2412_02080/Prop5.lean` | Small- and large-argument blockwise splitting of `curlyN_j` and `curlyM_j` against `polyQ`, subset Cauchy–Schwarz orthogonality bounds, and Proposition 2.3 (`prop5_of_params`, `prop5`). |
| `Papers/arxiv_2412_02080/SignedBlockEuler.lean` | Normalized GCD bilinear kernel `gcdKernel`, prime-power Euler factor `eulerFactor`, totient square-sum factorization, and $(k - 1)$-shifted Euler-product lower and upper bounds producing the exponent $(k - 1)^2 + 2(k - 1) = k^2 - 1$. |
| `Papers/arxiv_2412_02080/SignedBlockLog.lean` | Single-block logarithmic GCD bilinear bounds (`abs_blockGcdLog_le`) weighted by $\log \gcd(m_1, m_2)$ and $\log m_1$. |
| `Papers/arxiv_2412_02080/MultiBlockGcd.lean` | Power-support GCD bilinear bound (`powerGcdSum_le`) and multi-block factorizations across pairwise-disjoint prime blocks. |
| `Papers/arxiv_2412_02080/TwistedReduction.lean` | Factored twisted second moment reduction (`twisted_second_moment_factored_le`), barrier subset expansion, Euler-product block bounds, and $q^{19/20}$ remainder absorption. |
| `Papers/arxiv_2412_02080/Prop6.lean` | Proof of Proposition 2.4 (`prop6_of_params`, `prop6`) bounding the mollified central second moment $\sum_{\chi \pmod q}^\star \lvert L(\frac{1}{2}, \chi) \mathcal{M}(\chi, k - 1)\rvert^2$. |
| `Papers/arxiv_2412_02080/NegativeMoment.lean` | Simultaneous parameter selection (`exists_params_prop4_prop5_prop6`), Theorem 1.1 (`thmlowerbound`), unconditional extended-real corollary (`thmlowerbound_ennreal`), unconditional central non-vanishing for at least one primitive character modulo large primes, and infinite-prime joint non-vacuity witnesses. |
| `Papers/arxiv_2412_02080.lean` | Top-level umbrella module re-exporting all modules of the formalization. |

### Shared Library Additions (`PaperLib/NumberTheory/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib/NumberTheory/Analytic/TruncExpBounds.lean` | Real-argument evaluation, even-degree strict positivity and reciprocal product bound $\mathrm{Re}\,T_{2m}(x)\,\mathrm{Re}\,T_{2m}(-x) \ge 1$, complex Taylor-tail remainder bound, and odd-degree sharpness witnesses for `AnalyticNumberTheory.truncExp`. |
| `PaperLib/NumberTheory/LFunctions/DirichletSecondMoment.lean` | Parity-indexed archimedean Gamma factor, Gaussian-damped Mellin kernel and smoothed weight rapid decay, and unconditional smoothed approximate functional equation for $\lvert L(\frac{1}{2}, \chi)\rvert^2$. |
| `PaperLib/NumberTheory/LFunctions/DirichletTwistedMoment.lean` | Mellin double-pole contour evaluation of $\sum_{d \ge 1} W_\varepsilon(A d^2)/d$, fixed-parity character orthogonality modulo a prime, and hyperbola/residue-class bounds. |
| `PaperLib/NumberTheory/LFunctions/DirichletTwistedBounds.lean` | Off-diagonal congruence branch bounds, diagonal GCD rescaling, parity-offset weight bounds, and $q$-divisible tail estimates. |
| `PaperLib/NumberTheory/LFunctions/DirichletTwistedAsymp.lean` | Unconditional twisted second moment asymptotic (`DirichletCharacter.exists_twisted_second_moment_asymptotic`) for primitive Dirichlet $L$-functions modulo a prime twisted by short Dirichlet polynomials of length $L \le q^{1/10}$. |
