# A Minimal Gröbner Basis for Simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-Modules (`arXiv:2401.01634v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, proposition, theorem, corollary, ideal presentation, and
worked example in Ghislain Fourier and León van Eß, *A minimal Gröbner basis for simple
$\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules* (`arXiv:2401.01634v2`).

## Formalization Notes

This section records minor statement discrepancies, typographical conventions, and bibliographic
clarifications encountered while formalizing Ghislain Fourier and León van Eß, *A minimal Gröbner
basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules* (`arXiv:2401.01634v2`,
`main.tex`) in Lean 4 under standard Lean axioms. Each item below
pairs a concrete Lean witness for the literal printed formula with the intended statement proved
throughout the formalization.

### 1. Dyck Partial Order on Positive Roots (`main.tex:86`)

- **Printed text (`main.tex:86`)**:
  $$\alpha_{i,j} \le \alpha_{k,\ell} :\Longleftrightarrow i \le j \text{ and } j \le \ell.$$
- **Formalization note**: The left conjunct $i \le j$ omits $k$, making the literal relation fail
  antisymmetry whenever $i \ne k$ and $j = \ell$ (for example $\alpha_{1,2}$ and $\alpha_{2,2}$ in
  $\mathfrak{sl}_3$). Following Feigin–Fourier–Littelmann `[FFLa1, FFLa2]`, the intended Dyck
  partial order compares left and right endpoints componentwise:
  $$\alpha_{i,j} \le \alpha_{k,\ell} :\Longleftrightarrow i \le k \text{ and } j \le \ell.$$
- **Lean declarations**:
  - Non-antisymmetry witness for the literal formula:
    `Papers.arxiv_2401_01634.erratum_dyck_order_not_antisymm`
  - Componentwise Dyck partial orders:
    `Papers.arxiv_2401_01634.typeAPosRoot_le_iff`,
    `Papers.arxiv_2401_01634.typeCPosRoot_le_iff`

### 2. Partition-Coordinate Degree Bound in Type $A$ (`main.tex:108, 165-166, 208`)

- **Printed text (`main.tex:108, 165-166`)**: With $\lambda = \sum_{i=1}^n m_i \omega_i$ and
  $\lambda_i = \sum_{j=i}^n m_j$ (`main.tex:108`), Definition 4 writes the
  minimal-violation degree condition as $\deg \mathbf{s} = |\lambda_j - \lambda_i| + 1$ and the
  sub-violation bound as $\deg \mathbf{t} \le |\lambda_l - \lambda_k|$.
- **Formalization note**: Under $\lambda_i = \sum_{r=i}^n m_r$, the sum of Dynkin labels along a
  Dyck path from $\alpha_i$ to $\alpha_j$ ($i \le j$) is
  $$m_i + \dots + m_j = \lambda_i - \lambda_{j+1}$$
  (with $\lambda_{n+1} = 0$), whereas $|\lambda_j - \lambda_i| = \lambda_i - \lambda_j$ drops $m_j$
  and gives $|\lambda_i - \lambda_i| + 1 = 1$ when $i = j$ (for instance $f_{\alpha_1}^1 \notin
  I_{\omega_1 + \omega_2}$ in $\mathfrak{sl}_3$, whereas $f_{\alpha_1}^{m_1 + 1} = f_{\alpha_1}^2
  \in I_{\omega_1 + \omega_2}$, matching the paper's own worked example on `main.tex:51`).
- **Lean declarations**:
  - Witness at $\lambda = \omega_1 + \omega_2$ in $\mathfrak{sl}_3(\mathbb{Q})$:
    `Papers.arxiv_2401_01634.erratum_literal_abs_sub_not_in_ideal_sl3`
  - Partition identity $m_i + \dots + m_j = \lambda_i - \lambda_{j+1}$:
    `Papers.arxiv_2401_01634.typeADyckBound_eq_partition_sub`

### 3. Simple Coroots vs. All Positive Coroots in $M_\lambda$ (`main.tex:162`)

- **Printed text (`main.tex:162`)**: Definition 4 defines the Borel part of $M_\lambda$ as
  $\{ e_\alpha, h_\alpha - \lambda(h_\alpha) \mid \alpha \in R^+ \}$.
- **Formalization note**: For rank $n \ge 2$, non-simple coroots decompose as nonnegative integer
  combinations of simple coroots (e.g. $h_{\alpha_1 + \alpha_2} = h_{\alpha_1} + h_{\alpha_2}$ in
  $\mathfrak{sl}_3$). Under `degRevLex` on the triangular PBW basis with simple coroots ordered
  linearly, $h_{\alpha_1 + \alpha_2} - \lambda(h_{\alpha_1 + \alpha_2})$ and
  $h_{\alpha_1} - \lambda(h_{\alpha_1})$ share the same leading monomial $h_{\alpha_1}$, so keeping
  all $\alpha \in R^+$ yields a non-minimal Gröbner basis; restricting the Cartan generators to
  simple roots $\alpha_i$ ($1 \le i \le n$), as in the paper's worked $\mathfrak{sl}_3$ display on
  `main.tex:51`, yields a minimal Gröbner basis. We formalize both sets and prove both properties.
- **Lean declarations**:
  - Non-minimality witness for all positive coroots in $\mathfrak{sl}_3(\mathbb{Q})$:
    `Papers.arxiv_2401_01634.erratum_allPosCoroots_not_minimal_sl3`
  - Unpruned positive-coroot Gröbner basis theorem:
    `Papers.arxiv_2401_01634.StraighteningGroebnerPackage.isPBWLeftGrobnerBasis_groebnerSetAllPosCoroots`
  - Minimal Gröbner basis theorems with simple coroots:
    `Papers.arxiv_2401_01634.typeA_isMinimalPBWLeftGrobnerBasis`,
    `Papers.arxiv_2401_01634.typeC_isMinimalPBWLeftGrobnerBasis`

### 4. Long-End Starting Root Power in Type $C_n$ (`main.tex:164, 208`)

- **Printed text (`main.tex:164, 208`)**: Definition 4 and Step 1 write the straightening
  generators uniformly as $\partial_{\mathbf{s}} f_{i,j}^{\deg \mathbf{s}}$ for $1 \le i \le j \le
  n$ and state $f_{i,j}^{\deg \mathbf{s}} = 0$ in $V(\lambda)$ when $\mathbf{s}$ violates a Dyck
  path $\mathbf{p} \in D_{i,j}$.
- **Formalization note**: In Type $C_n$, a Dyck path in $D_{i,n}$ (`isLongEnd = true`, `main.tex:94`)
  carries the FFLV bound $m_i + \dots + m_n$, which equals $\lambda(h_{\alpha_{i,\overline{i}}})$
  for the long root $\alpha_{i,\overline{i}} = 2\varepsilon_i$. By contrast, a short root
  $\alpha_{i,\overline{c}} = \varepsilon_i + \varepsilon_c$ ($i < c$) has coroot $H_i + H_c$ with
  pairing $(m_i + \dots + m_n) + (m_c + \dots + m_n)$. For example, in $\mathfrak{sp}_4(\mathbb{Q})$
  at $\lambda = \omega_2$ (`m = ![0, 1]`), $\mathbf{s} = 2 e_{\varepsilon_1 + \varepsilon_2}$ is a
  minimal violation of degree $2$, and $f_{\varepsilon_1 + \varepsilon_2}^2 \notin I_{\omega_2}$
  whereas $f_{2\varepsilon_1}^2 \in I_{\omega_2}$. Following `[FFLa2, Theorem 3.4]` (cited on
  `main.tex:121`), `typeCStartRoot` starts long-end minimal violations from the long root
  $\alpha_{\ell,\overline{\ell}}$ ($2\varepsilon_\ell$) and Levi minimal violations ($b' < n - 1$)
  from $\alpha_{\ell, j}$ ($\varepsilon_\ell - \varepsilon_{j+1}$).
- **Lean declarations**:
  - Concrete $\mathfrak{sp}_4(\mathbb{Q})$ witness at $\lambda = \omega_2$:
    `Papers.arxiv_2401_01634.erratum_sp4_short_root_pow_not_in_ideal`
  - Type $C_n$ starting root and leading-monomial theorem:
    `Papers.arxiv_2401_01634.typeCStartRoot`,
    `Papers.arxiv_2401_01634.typeC_straightening_leading`

### 5. Degenerate Ideal Formulation in Corollary 6 (`main.tex:176-178`)

- **Printed text (`main.tex:176-178`)**: "If $K^a(\lambda)$ is the left ideal in
  $S(\mathfrak{n}^-) U(\mathfrak{b})$ generated by $I^a(\lambda)$, then $M_\lambda$ is also a
  minimal Gröbner basis of $K^a(\lambda)$."
- **Formalization note**: In the enveloping algebra $U(\mathfrak{g}^a) \cong S(\mathfrak{n}^-)
  \rtimes U(\mathfrak{b})$ of the PBW-degenerate Lie algebra $\mathfrak{g}^a = \mathfrak{n}^-_{\mathrm{ab}}
  \rtimes \mathfrak{b}$, the left ideal $K^a(\lambda) = U(\mathfrak{g}^a) I^a(\lambda)$ generated
  solely by $I^a(\lambda) \subseteq S(\mathfrak{n}^-)$ does not contain the Borel generators
  $e_\alpha$ or $h_{\alpha_i} - \lambda(h_{\alpha_i})$ (since $\lambda(h_{\alpha_i})$ may be
  nonzero while $I^a(\lambda)$ has zero constant term at degree $0$); its minimal Gröbner basis is
  the negative-root straightening subset of $M_\lambda^a$. Conversely, the full degenerate set
  $M_\lambda^a$ (including $e_\alpha$ and $h_{\alpha_i} - \lambda(h_{\alpha_i})$) is a minimal
  Gröbner basis of the full annihilator left ideal $K^a_{\mathrm{def}}(\lambda)$ of $v_\lambda
  \in V^a(\lambda)$ in $U(\mathfrak{g}^a)$, with standard monomials matching the FFLV polytope. Both
  formulations are formalized in full generality.
- **Lean declarations**:
  - Literal $K^a(\lambda)$ formulation:
    `Papers.arxiv_2401_01634.typeA_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal`,
    `Papers.arxiv_2401_01634.typeC_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal`
  - Full annihilator $K^a_{\mathrm{def}}(\lambda)$ formulation:
    `Papers.arxiv_2401_01634.typeA_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal`,
    `Papers.arxiv_2401_01634.typeC_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal`

### 6. Bibliographic Note on Fundamental Exterior-Power Realizations (`main.tex:121, 238`)

- **Context**: The bibliography (`bib.bib`) cites `[FFLa1, FFLa2]` for Theorem 2 (FFLV bases and
  fundamental-representation linear independence). Rather than assuming Theorem 2 externally, this
  formalization proves Theorem 2 from scratch in Lean 4 by realizing every fundamental highest
  weight representation $V(\omega_k)$ inside $\bigwedge^{k+1}(K^{n+1})$ (Type $A_n$) and
  $\bigwedge^{k+1}(K^{2n})$ (Type $C_n$) and establishing triangularity of the FFLV monomials with
  respect to a sum-of-squares index score (`typeA_fundamental_evalNeg_linearIndependent`,
  `typeC_fundamental_evalNeg_linearIndependent`), combined with the Minkowski sum decomposition of
  the Type $A_n$ and Type $C_n$ FFLV polytopes (`typeAFFLVSet_minkowski`, `typeCFFLVSet_minkowski`).

## Source & Attribution

- **Title**: *A minimal Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules*
- **Author(s)**: Ghislain Fourier, León van Eß
- **Copyright**: Copyright © 2024 Ghislain Fourier, León van Eß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01634 (`arXiv:2401.01634v2`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2401_01634` are proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved hypotheses:

- **Lie algebras & ground fields**: Stated over any field `K` of characteristic zero (`[Field K]
  [CharZero K]`, specializing directly to `ℂ` and `ℚ`) on the canonical Mathlib/TauCeti Lie
  algebras `LieAlgebra.SpecialLinear.sl (Fin (n + 1)) K` (Type $A_n$, $n \ge 1$, i.e.
  $\mathfrak{sl}_N$ for $N = n + 1 \ge 2$) and `LieAlgebra.Symplectic.sp (Fin n) K` (Type $C_n$,
  $n \ge 1$, i.e. $\mathfrak{sp}_{2n}$), together with their irreducible highest weight quotients
  `TauCeti.irreducibleQuotient` and universal enveloping algebras `UniversalEnvelopingAlgebra K L`.
- **Self-contained proof of FFLV bases and straightening**: Both cited pillars `[FFLa1]` and
  `[FFLa2]` (Theorem 2, the FFLV generator presentation of $I^a(\lambda)$, and the Type $A_n$ and
  Type $C_n$ straightening laws for arbitrary good orderings) are proved natively in Lean 4 via
  Minkowski sum decompositions of Dyck-path polytopes, exterior-power realizations of fundamental
  representations, and nonnegative combinatorial polynomial derivations.
- **Formalization notes (`## Formalization Notes`)**: Minor statement discrepancies in `main.tex:86` (Dyck
  partial order), `main.tex:108, 165-166` (partition difference $\lambda_i - \lambda_{j+1}$),
  `main.tex:162` (simple coroots in minimal $M_\lambda$ vs. all positive coroots), `main.tex:164,
  208` (long-root starting powers $f_{\ell,\overline{\ell}}^{\deg \mathbf{s}}$ in Type $C_n$), and
  `main.tex:176-178` (both formulations of Corollary 6) are documented with concrete Lean
  witnesses in `## Formalization Notes` above.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2401_01634.lean` | Root umbrella module re-exporting all 19 submodules |
| `DyckPaths.lean` | Generic poset chain/antichain combinatorics, height-graded good orders, minimal violations, and discrete Minkowski-sum reductions |
| `DyckPathsTypeA.lean` | Type $A_n$ positive roots, Dyck paths, good root orderings, FFLV polytope `typeAFFLVSet`, minimal violations, and Minkowski sum theorem |
| `DyckPathsTypeC.lean` | Type $C_n$ endpoints $0 < \dots < n-1 < \overline{n-2} < \dots < \overline{0}$, Dyck paths, good root orderings, `typeCFFLVSet`, minimal violations, and Minkowski sum theorem |
| `PBWGroebner.lean` | PBW leading degrees/terms, PBW-compatible monomial orders (`degRevLex`), left PBW Gröbner bases, normal-form division, and Proposition 1 |
| `PBWDegenerate.lean` | Associated graded isomorphism $\mathrm{gr}^{\mathrm{PBW}} U(\mathfrak{g}) \simeq S(\mathfrak{g})$, cyclic module degenerations $M^a$, and semi-abelianized algebra $\mathfrak{n}^-_{\mathrm{ab}} \rtimes \mathfrak{b}$ |
| `HighestWeightIdeal.lean` | Defining left ideal $I_\lambda$ of $V(\lambda)$, isomorphism $U(\mathfrak{g})/I_\lambda \simeq V(\lambda)$, Humphreys' presentation, PBW module filtration, and $I^a(\lambda)$ |
| `MinkowskiBasis.lean` | Cartan subrepresentation embedding $V(\lambda + \mu) \hookrightarrow V(\lambda) \otimes V(\mu)$ and Minkowski-sum linear-independence transfer for $I^a(\lambda)$ |
| `TriangularPBW.lean` | `TriangularPBWIndex`, block order $\mathfrak{n}^- > \mathfrak{h} > \mathfrak{n}^+$, and adapted triangular PBW bases `TriangularLieData` |
| `NegPolyProjection.lean` | Pure-$\mathfrak{n}^-$ polynomial projection, raising derivations `negDeriv`, and top-degree symbol intertwining with enveloping commutators `adU` |
| `GroebnerBridge.lean` | `StraighteningGroebnerPackage` proving Theorem 2, $I^a(\lambda)$ generators, Steps 1–3, Theorem 5, and the Introductory Theorem uniformly |
| `DegenerateGroebner.lean` | `TriangularDegenerateLie` ($\mathfrak{n}^-_{\mathrm{ab}} \rtimes \mathfrak{b}$) and both formulations of Corollary 6 |
| `StraighteningHelpers.lean` | Nonnegative `ℕ`-polynomial derivations `natDeriv`, `degRevLex` leading-monomial dominance, upper-triangular quadrant identity, and exterior-power square-score pivots |
| `TypeAStraightening.lean` | `typeATriangularLieData`, Type $A_n$ raising operators $\partial_{\mathbf{s}}$, and `typeA_straightening_leading` for all `GoodOrderTypeA n` |
| `TypeAGroebner.lean` | Fundamental linear independence in $\bigwedge^{k+1}(K^{n+1})$, `typeAGroebnerPackage`, all Type $A_n$ main theorems, $\mathfrak{sl}_3$/$\mathfrak{sl}_4$ examples, and errata witnesses |
| `TypeCKillingRootSystem.lean` | Diagonal Cartan subalgebra `spDiagonalCartan`, Killing root system and Bourbaki base `spKillingBase` of $\mathfrak{sp}_{2n}(K)$, `typeCTriangularLieData`, and coroot pairings |
| `TypeCStraighteningOps.lean` | Symplectic $(2n) \times (2n)$ matrix invariant `typeCSymMatrix`, `typeCStartRoot`, `typeCDiffOps`, and exact symplectic `negDeriv` formulas |
| `TypeCStraighteningStage1.lean` | Type $C_n$ Stage 1 combinatorial derivation evaluations (Levi short case and long-root case) and Stage 2 row-sum transition |
| `TypeCStraightening.lean` | Unified Type $C_n$ Stage 2 evaluation and `typeC_straightening_leading` for all `GoodOrderTypeC n` |
| `TypeCGroebner.lean` | Fundamental linear independence in $\bigwedge^{k+1}(K^{2n})$, `typeCGroebnerPackage`, all Type $C_n$ main theorems, and $\mathfrak{sp}_4(\mathbb{Q})$ witnesses |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Mathematical Statement | Primary Lean Declarations (`Papers.arxiv_2401_01634.*`) |
| :--- | :--- | :--- |
| Introductory `thm*` (`main.tex:46-48`) | $M_\lambda$ is a minimal left Gröbner basis of $I_\lambda$ and its induced monomial basis of $V(\lambda)$ is the FFLV basis (types $A$ and $C$) | `typeA_isMinimalPBWLeftGrobnerBasis`, `typeA_inducedStandardBasis_eq_fflvBasis`, `typeC_isMinimalPBWLeftGrobnerBasis`, `typeC_inducedStandardBasis_eq_fflvBasis` |
| $\mathfrak{sl}_3$ Adjoint Example (`main.tex:49-52`) | Explicit monic straightening generator $f_{\alpha_2} f_{\alpha_1+\alpha_2} f_{\alpha_1} + \tfrac{1}{2} f_{\alpha_1+\alpha_2}^2$ in $M_{\omega_1 + \omega_2}$ for $\mathfrak{sl}_3$ | `sl3AdjointViolation`, `sl3_adjoint_straightening_monic_eq`, `sl3_adjoint_minimalGrobnerBasis_witness` |
| $\mathfrak{sl}_4$ Non-Reducedness (`main.tex:57-61`) | At $\lambda = \omega_1 + \omega_2 + 2\omega_3$ in $\mathfrak{sl}_4$, $g_{\mathrm{nr}} \in M_\lambda$ has tail monomial $f_{\alpha_2}^2 f_{\alpha_{1,3}}^3$ divisible by $f_{\alpha_2}^2 \in M_\lambda$, so $M_\lambda$ is not reduced | `sl4NonReducedViolation`, `sl4_groebnerSet_not_tailReduced` |
| Section 2.1 (`main.tex:76-83`) | PBW filtration $U(\mathfrak{a})_s$, associated graded $\mathrm{gr}\, U(\mathfrak{a}) \cong S(\mathfrak{a})$, cyclic degeneration $V^a(\lambda)$, defining ideal $I^a(\lambda)$, and $S(\mathfrak{n}^-) \rtimes U(\mathfrak{b})$ action | `pbwGradedRingEquiv`, `PBWDegenerateModule`, `pbwModuleFiltration`, `pbwDegenerateIdeal`, `SemiAbelianizedLie`, `TriangularDegenerateLie` |
| Section 2.1 (`main.tex:84-94`) | Positive root partial order, Dyck paths $D_{i,j}$ / $D_{i,n}$, and FFLV polytopes in types $A$ and $C$ | `TypeADyckPath`, `typeAFFLVSet`, `TypeCDyckPath`, `typeCFFLVSet` |
| Theorem 2 (`main.tex:96-102`) | FFLV monomials form a basis of $V^a(\lambda)$ and, for any fixed ordering in the monomials, a basis of $V(\lambda)$ | `typeA_fflvDegenerateBasis`, `typeA_fflvOrderedModuleBasis`, `typeC_fflvDegenerateBasis`, `typeC_fflvOrderedModuleBasis` |
| Display (`main.tex:104`) | $I^a(\lambda)$ is generated as an ideal in $S(\mathfrak{n}^-)$ by $\{ U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \}$ | `fflvDegenerateGenerators`, `typeA_pbwDegenerateIdeal_eq_span_fflv`, `typeC_pbwDegenerateIdeal_eq_span_fflv` |
| Section 2.2 (`main.tex:107-112`) | Good orderings on $R^+$, induced `degRevLex` on $U(\mathfrak{n}^-)$, and extension $\mathfrak{n}^- > \mathfrak{h} > \mathfrak{n}^+$ on $U(\mathfrak{g})$ | `GoodOrderTypeA`, `canonicalGoodOrderTypeA`, `GoodOrderTypeC`, `canonicalGoodOrderTypeC`, `triangularPBWLinearOrder`, `isPBWCompatibleOrder_degRevLex` |
| Displays (`main.tex:114-125`) | Row/column sums $s_{\bullet, j}$, $s_{i, \bullet}$, differential operators $\partial_{\mathbf{s}}$ in types $A$ and $C$, and $\mathrm{LM}(\partial_{\mathbf{s}} f_{\alpha_{\mathbf{s}}}^{\deg \mathbf{s}}) = f^{\mathbf{s}}$ | `typeAColSum`, `typeARowSum`, `typeADiffOps`, `typeA_straightening_leading`, `typeCDiffOps`, `typeC_straightening_leading` |
| Definition 4 (`main.tex:161-170`) | Minimal Gröbner basis candidate $M_\lambda$ indexed by minimal FFLV violations | `typeAMinimalViolations`, `typeAGroebnerSet`, `typeCMinimalViolations`, `typeCGroebnerSet`, `StraighteningGroebnerPackage.groebnerSet` |
| Theorem 5 (`main.tex:172-174`) | $M_\lambda$ is a minimal left PBW Gröbner basis of $I_\lambda$ | `typeA_isMinimalPBWLeftGrobnerBasis`, `typeA_exists_minimalGrobnerBasis_of_isDominantIntegral`, `typeC_isMinimalPBWLeftGrobnerBasis`, `typeC_exists_minimalGrobnerBasis_of_isDominantIntegral` |
| Corollary 6 (`main.tex:176-178`) | Minimal Gröbner basis of the PBW-degenerate left ideal in $S(\mathfrak{n}^-) \rtimes U(\mathfrak{b})$ (both literal $K^a(\lambda)$ and full annihilator $K^a_{\mathrm{def}}(\lambda)$) | `typeA_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal`, `typeA_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal`, `typeC_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal`, `typeC_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal` |
| Proposition 1 (`main.tex:188-194`) | Reordering an ordered PBW monomial product $f_{\beta_1}^{s_1} \cdots f_{\beta_k}^{s_k}$ by any permutation $\sigma$ changes it by an element of $U(\mathfrak{n}^-)_{s-1}$ | `pbwMonomial_perm_sub_mem_pbwFiltrationPrevious`, `pbwMonomial_perm_eq_add_mem_pbwFiltrationPrevious` |
| Section 3, Step 1 (`main.tex:200, 204-210`) | $M_\lambda$ generates the defining left ideal $I_\lambda$ ($J_\lambda = I_\lambda$) via Humphreys' generators (`[Hum78, Theorem 21.4]`) | `definingIdeal_eq_span_humphreysSimpleGenerators`, `typeA_span_groebnerSet_eq_definingIdeal`, `typeC_span_groebnerSet_eq_definingIdeal` |
| Section 3, Step 2 (`main.tex:201, 213-228`) | $M_\lambda$ is a left PBW Gröbner basis of $I_\lambda$ with standard monomials matching the FFLV set | `StraighteningGroebnerPackage.pbwStandardMonomials_groebnerSet`, `StraighteningGroebnerPackage.isPBWLeftGrobnerBasis_groebnerSet` |
| Section 3, Step 3 (`main.tex:202, 229-235`) | Pairwise non-divisibility of leading monomials and minimality of $M_\lambda$ | `not_le_of_mem_typeAMinimalViolations_of_ne`, `not_le_of_mem_typeCMinimalViolations_of_ne`, `StraighteningGroebnerPackage.isMinimalPBWLeftGrobnerBasis_groebnerSet` |
