# Noncommutative domains, universal operator models, and operator algebras, II (`arXiv:2404.09073`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Gelu Popescu, *Noncommutative domains, universal operator models,
and operator algebras, II*, `arXiv:2404.09073` (2024-04-13), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Noncommutative domains, universal operator models, and operator algebras, II*
- **Author(s)**: Gelu Popescu
- **Copyright**: Copyright © 2024 Gelu Popescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09073 (`arXiv:2404.09073v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, example, remark, proposition, theorem, and corollary across
Sections 1–6 of `arXiv:2404.09073` is formalized on canonical Hilbert space (`InnerProductSpace ℂ H`),
completed Hilbert tensor product (`HilbertTensor`), full Fock space (`lp (fun _ : FreeMonoid (Fin n) ↦ ℂ) 2`),
bounded operator C*-algebra (`H →L[ℂ] H`), compact ideal / Calkin algebra, operator system,
and Stinespring dilation carriers under standard Lean axioms.

Supporting results cited from the literature are also proved under standard Lean axioms, including:
- Arveson's boundary theorem (`PaperLib/Analysis/OperatorSpace/ArvesonBoundary.lean`, via
  Hamana's minimal-projection method),
- the regular-domain commutant lifting theorem (`Papers/arxiv_2404_09073/RegularCommutantLifting.lean`,
  via a lurking-isometry colligation and Redheffer transfer-function realization),
- irreducibility, compact-operator containment, and Wold decomposition for $C^*(\mathbf{W})$
  (`ModelCStar.lean`, `WoldDecomposition.lean`).

Three statements in `arXiv:2404.09073` (Example 1.8, Corollary 5.5 / Theorem 5.6, and Corollary 6.3)
require minor corrections; each is documented with a formalized counterexample and a sharp repaired
theorem in [Formalization Notes](#formalization-notes). Note also that for Example 1.8 ($\xi_s = 1 + \sum_{|\alpha|\ge 1}
(|\alpha|+1)^s Z_\alpha$), regularity and admissibility are proved for all $s \le 0$ via Kaluza's
lemma, admissibility is proved for $s = 1$ and $s = 2$, and admissibility is disproved for $s = 3$
(for every $n \ge 1$).

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2404_09073` and are re-exported by
`Papers/arxiv_2404_09073.lean`.

| Paper Section & Results | Module | Key Declarations |
|---|---|---|
| **Section 1** — Core definitions (Defs 1.1–1.4, Def 1.6) | `Defs.lean` | `FullFockSpace`, `wordOp`, `formalInv`, `IsAdmissible`, `IsRegular`, `weightedLeftCreation`, `InNoncommDomain`, `IsPureTuple`, `IsCuntzTuple`, `berezinKernel`, `HasUniversalModel`, `modelCStarAlg`, `hilbertDim` |
| **Section 1 & 2** — Prop 2.1, Thm 1.5 | `UniversalModel.lean` | `isPureTuple_weightedLeftCreation`, `isPureTuple_tensorModel`, `hasUniversalModel_iff_isPureTuple`, `theorem_universal_model` |
| **Section 1** — Examples 1.7 (Bergman) & 1.8 (Dirichlet) | `Examples.lean` | `bergmanWeights`, `formalInv_bergmanWeights`, `isRegular_bergmanWeights`, `defectNormConverges_bergmanWeights`, `isAdmissible_bergmanWeights`, `dirichletWeights`, `isRegular_dirichletWeights`, `isAdmissible_dirichletWeights_one`, `isAdmissible_dirichletWeights_two`, `not_isAdmissible_dirichletWeights_three` |
| **Section 2** — Regular $\Phi_g$ operator machinery | `RegularPhi.lean` | `seriesPow`, `regularPhi`, `hasSum_wot_regularPhi_of_mem`, `isPureTuple_iff_tendsto_regularPhi_pow_one` |
| **Section 2** — Thm 2.2, Thm 2.3, Thm 2.4, Cor 2.5 | `InvariantSubspaces.lean` | `PureDomainSubset`, `theorem_domain_inclusion_tfae`, `theorem_domain_inclusion_regular_iff`, `theorem_beurling_factorization`, `theorem_inv_subspace_beurling`, `corollary_inv_subspace_row_contraction` |
| **Section 2** — Prop 2.6, Thm 2.7 | `RegularEnvelopes.lean` | `lowerRegWeights`, `upperRegWeights`, `proposition_regular_domain_inclusions`, `theorem_beurling_general` |
| **Section 2** — Prop 2.8, Cor 2.9, Thm 2.10, Cor 2.11 | `Uniqueness.lean` | `proposition_cyclic_span_eq`, `corollary_reducing_subspace_iff`, `theorem_unique_multiAnalytic`, `corollary_unique_beurling` |
| **Section 3** — Thm 3.6, Thm 3.7 | `ModelCStar.lean` | `theorem_modelCStarAlg_isIrreducible`, `theorem_tensorModel_unitarilyEquiv_iff`, `theorem_compact_le_modelCStarAlg_of_ratioDiff`, `theorem_compact_le_wordStarSpan`, `theorem_compact_unique_minimal_ideal`, `theorem_modelCStarAlg_eq_wordStarSpan` |
| **Section 3** — Def 3.1, Prop 3.2, Prop 3.3, Prop 3.4, Thm 3.5, Thm 3.8, Cor 3.9 | `MinimalDilations.lean` | `IsModelDilation`, `IsMinimalDilation`, `dilationIndex`, `proposition_minimal_tfae`, `proposition_minimal_dim_le`, `proposition_minimal_dim_eq`, `proposition_many_finite`, `proposition_many_restrict`, `theorem_unitarilyEquiv_iff_canonical_dilation`, `theorem_unique_minimal_dilation`, `corollary_rank1_of_coinv`, `corollary_rank1_exists_coinv`, `corollary_rank1_unitarilyEquiv_iff` |
| **Section 4** — Thm 4.1, Thm 4.2 | `WoldDecomposition.lean` | `theorem_pure_ucp_map`, `theorem_pure_ucp_map_radiallyPure`, `IsCuntzRep`, `theorem_wold_decomposition`, `theorem_wold_unitarilyEquiv_iff` |
| **Section 4** — Thm 4.3, Cor 4.4, Cor 4.5, Remark 4.6, Cor 4.7 | `DilationTheory.lean` | `theorem_dilation`, `corollary_radiallyPureDomain_dilation_iff`, `corollary_minimal_dilation_unique`, `corollary_dilation_minimal_and_unique`, `remark_unitarilyEquiv_iff_dilations`, `corollary_pure_and_cuntz_dilation_iff` |
| **Section 5** — Regular-domain commutant lifting | `RegularCommutantLifting.lean` | `regular_commutant_lifting_isometry`, `regular_commutant_lifting` |
| **Section 5** — Prop 5.1, Thm 5.2, Cor 5.3, Thm 5.4, Cor 5.5, Thm 5.6 | `CommutantLifting.lean` | `proposition_commutant_reduction`, `theorem_commutant_lifting`, `corollary_multiAnalytic_factorization`, `theorem_multiAnalytic_douglas`, `corollary_right_inverse_repaired`, `theorem_toeplitz_corona_repaired`, `counterexample_corollary_right_inverse_as_printed`, `counterexample_theorem_toeplitz_corona_as_printed` |
| **Section 6** — Def 6.1, Thm 6.2, Cor 6.3, Cor 6.4, Ex 6.5–6.6, Prop 6.7, Cor 6.8, Prop 6.9 (rigidity) | `BoundaryProperty.lean` | `HasBoundaryProperty`, `theorem_hasBoundaryProperty`, `corollary_modelColumnGram_norm_and_essentialNorm`, `essentialNorm_modelColumnGram_le_limsup`, `not_exists_tendsto_colWeightSum_oscillatingWeights`, `corollary_radial_hasBoundaryProperty`, `example_dirichlet_hasBoundaryProperty`, `example_bergman_hasBoundaryProperty`, `proposition_commutant_sum_eq_one_scalar`, `corollary_leftCreation_not_hasBoundaryProperty`, `proposition_fullFockSpace_isRigid` |
| **Shared prerequisite** — Boundary representations & Arveson's boundary theorem | `PaperLib/Analysis/OperatorSpace/ArvesonBoundary.lean` | `OperatorSubsystem.IsBoundaryRepresentation`, `OperatorSubsystem.arveson_boundary_theorem`, `OperatorSubsystem.isBoundaryRepresentation_of_column_essentialNorm_lt_opNorm` |

## Formalization Notes

All line references below refer to the compiled source `main.tex`
of `arXiv:2404.09073` (submitted 2024-04-13). Each item is backed by a compiling Lean 4
counterexample on canonical carriers satisfying all standing assumptions of the paper, together
with a proved repaired statement.

### 1. Example 1.8 (Dirichlet-type weights, `main.tex:491-498`)

- **Statement in `arXiv:2404.09073`**: For every $s \in \mathbb{R}$, the free holomorphic function
  $\xi_s := 1 + \sum_{\alpha \in \mathbb{F}_n^+,\, |\alpha| \ge 1} (|\alpha| + 1)^s Z_\alpha$ is
  stated to be admissible (and regular for $s \le 0$).
- **Discrepancy**: Admissibility fails for $s = 3$ (and every $n \ge 1$). For $s = 3$, the radial
  coefficients $b_k = (k+1)^3$ have generating function
  $\sum_{k=0}^\infty (k+1)^3 z^k = (1 + 4z + z^2)/(1-z)^4$, whose formal inverse
  $\sum_{k=0}^\infty a_k z^k = (1-z)^4/(1+4z+z^2)$ satisfies the linear recurrence
  $a_k = -4 a_{k-1} - a_{k-2}$ for $k \ge 5$, giving exponential growth $|a_k| \ge 3^k$ (asymptotically
  $c(2+\sqrt{3})^k$). Consequently, the operator norms of the partial sums
  $\sum_{p=0}^k \sum_{|\alpha|=p} a_\alpha W_\alpha W_\alpha^*$ satisfy
  $\|\sum_{p=0}^k \sum_{|\alpha|=p} a_\alpha W_\alpha W_\alpha^*\| \ge |a_{k+1}| / (k+2)^3 \to \infty$
  as $k \to \infty$, violating Definition 1.1(c).
- **Counterexample**: `Papers.arxiv_2404_09073.not_isAdmissible_dirichletWeights_three` in
  `Papers/arxiv_2404_09073/Examples.lean` (proves `¬ IsAdmissible (dirichletWeights n 3)` for every
  $n \ge 1$).
- **Repaired statements**: `isRegular_dirichletWeights` and
  `isAdmissible_dirichletWeights_of_nonpos` (for all $s \le 0$, via Kaluza's lemma),
  `isAdmissible_dirichletWeights_one` ($s = 1$, also `defectNormConverges_dirichletWeights_one`),
  and `isAdmissible_dirichletWeights_two` ($s = 2$, via Abel summation) in
  `Papers/arxiv_2404_09073/Examples.lean`.

### 2. Corollary 5.5 (`main.tex:2006-2022`) and Theorem 5.6 (`main.tex:2024-2053`)

- **Statement in `arXiv:2404.09073`**: Under the standing assumptions of Section 5 (Theorem 5.4 /
  `main.tex:1964`, and explicitly restated in Theorem 5.6 at `main.tex:2026`, which also omits the
  inverse exponent in $\mathcal{D}_g$ and $\mathcal{D}_g^{\mathrm{pure}}$), $\mathcal{D}_{g^{-1}}$
  is assumed regular with $\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subseteq \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$,
  and for multi-analytic operators $E$ (resp. $\Phi_1, \ldots, \Phi_m$) satisfying
  $E(W_i^{(g)} \otimes I_{\mathcal{F}}) = (W_i^{(f_1)} \otimes I_{\mathcal{F}_1})E$, a right inverse
  (resp. lower bound $\sum_k \|\Phi_k^* x\|^2 \ge \delta \|x\|^2$) is asserted to yield a
  multi-analytic right inverse $F$ (resp. $\Psi_1, \ldots, \Psi_m$) intertwining
  $F(W_i^{(f_1)} \otimes I_{\mathcal{F}_1}) = (W_i^{(g)} \otimes I_{\mathcal{F}})F$.
- **Discrepancy**: Applying Theorem 5.4 to $G = \sqrt{\delta}\, I$ and $B = E$
  requires the intertwining direction of $G$ to match the regular domain, which reverses the roles
  of $f_1$ and $g$. Under the printed direction ($\mathcal{D}_{g^{-1}}$ regular and
  $\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subseteq \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$), take
  $n = 1$, $g(z) = (1-z)^{-1}$ (Szegő weights, $W^{(g)} = S$), and $f_1(z) = (1-2z)^{-1}$
  ($W^{(f_1)} = \tfrac{1}{\sqrt{2}} S$). Then $\mathcal{D}_{g^{-1}}$ is regular and
  $\mathcal{D}_{f_1^{-1}}^{\mathrm{pure}} \subseteq \mathcal{D}_{g^{-1}}^{\mathrm{pure}}$. Taking
  $E := V^*$ where $V$ is an intertwining isometry $V(W^{(f_1)*} \otimes I_{\mathbb{C}}) =
  (W^{(g)*} \otimes I_{\mathcal{F}})V$, $E$ is a co-isometry (hence has bounded right inverse $V$
  and satisfies $\|E^* x\|^2 = \|x\|^2$), yet any bounded $F$ with
  $F(W^{(f_1)} \otimes I_{\mathbb{C}}) = (W^{(g)} \otimes I_{\mathcal{F}})F$ satisfies
  $\|F x\| = \|(W^{(g)} \otimes I_{\mathcal{F}})^k F x\| = \|F (W^{(f_1)} \otimes I_{\mathbb{C}})^k x\|
  \le 2^{-k/2} \|F\| \|x\| \to 0$, forcing $F = 0$, so $E F = I$ is impossible.
- **Counterexamples**: `Papers.arxiv_2404_09073.counterexample_corollary_right_inverse_as_printed`
  and `Papers.arxiv_2404_09073.counterexample_theorem_toeplitz_corona_as_printed` in
  `Papers/arxiv_2404_09073/CommutantLifting.lean`.
- **Repaired statements**: `corollary_right_inverse_repaired` and `theorem_toeplitz_corona_repaired`
  in `Papers/arxiv_2404_09073/CommutantLifting.lean`, assuming $\mathcal{D}_{f_1^{-1}}$ is regular
  and $\mathcal{D}_{g^{-1}}^{\mathrm{pure}} \subseteq \mathcal{D}_{f_1^{-1}}^{\mathrm{pure}}$ (with
  the inverse exponents restored).

### 3. Corollary 6.3 (`main.tex:2143-2160`)

- **Statement in `arXiv:2404.09073`**: Under positive bounded weights and the ratio-difference
  condition $\lim_{\gamma \to \infty} (b_{g_p\gamma}/b_{g_i g_p \gamma} - b_\gamma/b_{g_p\gamma}) = 0$
  for some $i$ and all $p$, the corollary asserts
  $\|\sum_{i=1}^n W_i^* W_i\|_e \le \lim_{\gamma \to \infty} \sum_{i=1}^n b_\gamma / b_{g_i \gamma}$
  without assuming that the limit exists.
- **Discrepancy**: The ratio-difference condition alone does not imply that
  $\sum_{i=1}^n b_\gamma / b_{g_i \gamma}$ converges as $\gamma \to \infty$. For $n = 1$, defining
  weights recursively by $b_0 = 1$ and $b_k / b_{k+1} = 2 + \sin(\sqrt{k})$ gives a free holomorphic
  function with positive bounded weight ratios satisfying
  $b_{k+1}/b_{k+2} - b_k/b_{k+1} = \sin(\sqrt{k+1}) - \sin(\sqrt{k}) \to 0$, while
  $b_k / b_{k+1}$ oscillates between $1$ and $3$ and has no limit along the cofinite filter.
- **Counterexample**: `Papers.arxiv_2404_09073.not_exists_tendsto_colWeightSum_oscillatingWeights`
  (together with `hasPositiveBoundedWeights_oscillatingWeights`,
  `isFreeHolomorphic_oscillatingWeights`, and `ratioDiffTendstoZero_oscillatingWeights`) in
  `Papers/arxiv_2404_09073/BoundaryProperty.lean`.
- **Repaired statements**: `corollary_modelColumnGram_norm_and_essentialNorm` (assuming the cofinite
  limit exists, as in Theorem 6.2(ii)) and `essentialNorm_modelColumnGram_le_limsup` (unconditional
  bound using $\limsup$ along `Filter.cofinite`) in
  `Papers/arxiv_2404_09073/BoundaryProperty.lean`.
