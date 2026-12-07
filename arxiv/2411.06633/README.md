# Categorical Representation of DRC-Semigroups (`arXiv:2411.06633`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Categorical representation of DRC-semigroups* by James East, Matthias Fresacher, P.A. Azeef Muhammed, and Timothy Stokes (`arXiv:2411.06633`).

## Formalization Notes

Source: James East, Matthias Fresacher, P.A. Azeef Muhammed, and Timothy Stokes, *Categorical representation of DRC-semigroups*, `arXiv:2411.06633` (`DRC.tex`).

Below we document three statement discrepancies encountered while formalizing the compiled TeX source, each paired with a compiling counterexample on genuine mathematical carriers satisfying the source's assumptions and the corresponding amended theorem.

---

### 1. Restriction Characterization of Biordered Categories — Lemma 2.1 (`\label{lem:BC}`, `DRC.tex` lines 654–680)

- **Source location**: Section 2, Lemma 2.1 (`\label{lem:BC}`, `DRC.tex` lines 654–680, in `arXiv:2411.06633`).
- **Note**: Lemma 2.1 states that if $\mathcal{C}$ is a small category equipped with a partial order $\le$ on its object set $v\mathcal{C}$ and restriction operations ${}_p\downharpoonleft a$ ($p \le \mathbf{d}(a)$) and $a\downharpoonright_q$ ($q \le \mathbf{r}(a)$) satisfying axioms `(O1)`–`(O4)`, then $(\mathcal{C}, \le_l, \le_r)$ is a biordered category under $a \le_l b \iff a = {}_{\mathbf{d}(a)}\downharpoonleft b$ and $a \le_r b \iff a = b\downharpoonright_{\mathbf{r}(a)}$. While `(O1)`–`(O4)` suffice for groupoids (where left cancellation forces ${}_p\downharpoonleft q = p$ for $p \le q$ in $v\mathcal{C}$), in a general small category with non-invertible idempotent endomorphisms, `(O1)`–`(O4)` alone allow ${}_p\downharpoonleft q$ ($p < q$ in $v\mathcal{C}$) to be a non-identity idempotent $e : p \to p$. In that case $e \le_l q$ holds while $\mathbf{d}(e) = p \not\le_l q = \mathbf{d}(q)$, so domain monotonicity (`dom_mono_left`) and agreement with $\le$ on $v\mathcal{C}$ do not hold.
- **Lean counterexample**: `Papers.arxiv_2411_06633.lemBC_O1_O4_counterexample` on the small category `Papers.arxiv_2411_06633.O1O4Counterexample` in `Papers/arxiv_2411_06633/BiorderedCategory.lean` verifies all hypotheses `(O1)`–`(O4)` and disproves `dom_mono_left`.
- **Formalized statement**: Adding the object-restriction compatibility condition ${}_p\downharpoonleft q = p = q\downharpoonright_p$ for all $p \le q$ in $v\mathcal{C}$ (which holds in every biordered category by `Papers.arxiv_2411_06633.BiorderedCat.restrictions_O1_to_O4`) yields the biordered category structure in `Papers.arxiv_2411_06633.BiorderedCat.ofRestrictions` (`Papers/arxiv_2411_06633/BiorderedCategory.lean`).

---

### 2. $3 \times 3$ Real Matrix Example for Imaoka's Axioms `(P4')` and `(P5')` — Section 9.3 (`DRC.tex` lines 3038–3049)

- **Source location**: Section 9.3, display equations on `DRC.tex` lines 3038–3049 (`arXiv:2411.06633`).
- **Note**: To illustrate that the projection algebra of a $*$-regular semigroup need not satisfy Imaoka's axioms `(P4')` ($t\theta_p\theta_q\theta_p = t\theta_{q\theta_p}$) and `(P5')` ($t\theta_p\theta_q\theta_p\theta_q = t\theta_p\theta_q$), the text specifies the three symmetric idempotent matrices in $M_3(\mathbb{R})$:
  $$t = \begin{pmatrix} \tfrac{1}{2} & \tfrac{1}{2} & 0 \\ \tfrac{1}{2} & \tfrac{1}{2} & 0 \\ 0 & 0 & 1 \end{pmatrix}, \quad p = \begin{pmatrix} \tfrac{1}{2} & 0 & \tfrac{1}{2} \\ 0 & 1 & 0 \\ \tfrac{1}{2} & 0 & \tfrac{1}{2} \end{pmatrix}, \quad q = \begin{pmatrix} 1 & 0 & 0 \\ 0 & \tfrac{1}{2} & \tfrac{1}{2} \\ 0 & \tfrac{1}{2} & \tfrac{1}{2} \end{pmatrix}.$$
  Because all three projections have rank $2$ in $\mathbb{R}^3$ with non-orthogonal column spaces satisfying $q\theta_p = p$, $p\theta_q = q$, and $t\theta_p = p$, this particular triple satisfies $t\theta_p\theta_q\theta_p = p = t\theta_{q\theta_p}$ and $t\theta_p\theta_q\theta_p\theta_q = q = t\theta_p\theta_q$.
- **Lean counterexample**: `Papers.arxiv_2411_06633.erratum_p4_holds` and `Papers.arxiv_2411_06633.erratum_p5_holds` in `Papers/arxiv_2411_06633/MatrixExamples.lean` prove on `Matrix (Fin 3) (Fin 3) ℝ` that both `(P4')` and `(P5')` hold for `(erratumT, erratumP, erratumQ)`.
- **Formalized statement**: Keeping `erratumP` and `erratumQ` and replacing $t$ by the rank-$1$ projection $\mathrm{diag}(1, 0, 0) \in \mathbb{P}(M_3(\mathbb{R}))$ (`Papers.arxiv_2411_06633.repairedT`) yields a triple in $M_3(\mathbb{R})$ violating both `(P4')` and `(P5')`, proved in `Papers.arxiv_2411_06633.repaired_not_p4` and `Papers.arxiv_2411_06633.repaired_not_p5` (`Papers/arxiv_2411_06633/MatrixExamples.lean`) and on the general $*$-regular carrier in `Papers.arxiv_2411_06633.matrix_finThree_not_p4'` and `Papers.arxiv_2411_06633.matrix_finThree_not_p5'` (`Papers/arxiv_2411_06633/StarSemigroups.lean`).

---

### 3. Distinction Between $\theta$ and $\delta$ in `(G1b)` for DRC-Restriction Semigroups — Section 10.2 (`DRC.tex` line 3387)

- **Source location**: Section 10.2, `DRC.tex` line 3387 referencing `\eqref{eq:G1b}` on line 3170 (`arXiv:2411.06633`).
- **Note**: Section 10.2 notes that in a DRC-restriction semigroup $S$, the projection algebra $\mathbb{P}(S)$ need not be symmetric ($\theta_p \ne \delta_p$), while $\vartheta_a$ and $\vardelta_a$ are always projection-algebra morphisms, and states that this leads to the equivalent conditions in the analogue of `(C1)` in Die and Wang (2024), including equation `\eqref{eq:G1b}` ($\theta_{p\Theta_a} = \Delta_a\theta_p\Theta_a$, formulated in Remark 9.14 for regular $*$-semigroups where $\theta = \delta$). When $\theta_p \ne \delta_p$, literal $\theta_{p\Theta_a} = \Delta_a\theta_p\Theta_a$ does not hold in general (for a projection $a = p \in \mathbb{P}(S)$, the left-hand side evaluates to $\theta_p$ whereas the right-hand side evaluates to $\delta_p$).
- **Lean counterexample**: `Papers.arxiv_2411_06633.NonSymmDRCRest.literal_G1b_counterexample` on the 4-element non-symmetric DRC-restriction semigroup `Papers.arxiv_2411_06633.NonSymmDRCRest` in `Papers/arxiv_2411_06633/DRCRestrictionSemigroup.lean` disproves literal $t\theta_{p\Theta_a} = ((t\Delta_a)\theta_p)\Theta_a$ at $a = 1$, $p = 1$, $t = 2$.
- **Formalized statement**: Replacing $\theta$ with $\delta$ in the non-symmetric setting gives the dual pair of identities $\delta_{p\Theta_a} = \Delta_a\delta_p\Theta_a$ and $\theta_{q\Delta_a} = \Theta_a\theta_q\Delta_a$ (which reduce to `\eqref{eq:G1b}` whenever $\theta = \delta$), proved for every DRC-restriction semigroup in `Papers.arxiv_2411_06633.drcr_de_thMap_eq` and `Papers.arxiv_2411_06633.drcr_th_deMap_eq` (`Papers/arxiv_2411_06633/DRCRestrictionSemigroup.lean`), from which all subsequent $b$-linked pair simplifications in Section 10.2 follow without symmetry assumptions.

## Source & Attribution

- **Title**: *Categorical representation of DRC-semigroups*
- **Author(s)**: James East, Matthias Fresacher, P.A. Azeef Muhammed, Timothy Stokes
- **Copyright**: Copyright © 2026 James East, Matthias Fresacher, P.A. Azeef Muhammed, Timothy Stokes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06633 (`arXiv:2411.06633v1`); DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006; *Journal of Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every section (Sections 1–10, including Figure 1) of `arXiv:2411.06633` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conditional hypotheses.

All declarations reside in `namespace Papers.arxiv_2411_06633` and interoperate directly with shared upstream carriers:
- `CategoryTheory.Category`, `CategoryTheory.Functor`, `CategoryTheory.ConcreteCategory`, `CategoryTheory.Equivalence`, `CategoryTheory.Adjunction`, `CategoryTheory.Coreflective`, and `CategoryTheory.Groupoid` from `Mathlib`;
- `Semigroup.GreenL`, `Semigroup.GreenR`, `Semigroup.GreenH`, `Semigroup.GreenD`, `Semigroup.GreenJ`, and `Semigroup.IsRegular` from `PaperLib.GroupTheory.Semigroup.GreenRelations`;
- `RegularStarSemigroup` and `StarMulHom` from `PaperLib.GroupTheory.Semigroup.RegularStar`;
- `PresentedSemigroup` and `SemigroupPresentation.con` from `PaperLib.GroupTheory.Semigroup.Presentation`;
- `InverseSemigroup` from `PaperLib.Algebra.Group.InverseSemigroup`;
- `Matrix.pinv` and `Matrix.IsMoorePenroseInverse` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (alongside matrix rank and range infrastructure from `TauCeti`).

Three statement discrepancies in the compiled source (Lemma 2.1's restriction axioms on non-groupoid small categories, a $3 \times 3$ matrix triple in Section 9.3, and the $\delta/\theta$ form of `(G1b)` in Section 10.2) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| §2 Preliminaries on biordered categories | `Papers/arxiv_2411_06633/BiorderedCategory.lean` | Single-sorted small categories `SmallAlgCat`, left/right/biordered categories `BiorderedCat`, concrete category `BCCat` and opposite duality `BCCat.opFunctor`, restriction characterization `BiorderedCat.ofRestrictions` (`lem:BC`), down-set maps `vtMap`/`vdMap`, and biordered congruences and quotients `QuotientBiorderedCat`. |
| §3 DRC-semigroups | `Papers/arxiv_2411_06633/DRCSemigroup.lean` | `DRCSemigroup`, `DRCCat`, opposite duality, projections `projSet`/`Proj` and partial order `projLE`, projection operations `drcTheta`/`drcDelta` satisfying `(PS1)`–`(PS2)`, biordered category `catOfDRC`, and functor `cFunctor : DRCCat ⥤ BCCat`. |
| §§4.1–4.2 Projection algebras | `Papers/arxiv_2411_06633/ProjectionAlgebra.lean` | `ProjectionAlgebra` (`(P1)`–`(P5)`), equivalence with Jones' binary laws `(LP1)`–`(LP4)` / `(RP1)`–`(RP4)` / `(PA1)`–`(PA2)`, derived laws `(P6)`–`(P10)`, natural partial order `paLE`, relation `projF` and $\mathcal{F}$-chains, `PACat`, and forgetful functor `projAlgFunctor : DRCCat ⥤ PACat`. |
| §4.3 Chain category | `Papers/arxiv_2411_06633/ChainCategory.lean` | Path category `PathCat P`, path restrictions (`lem:leql1`–`lem:leql4`), minimal biordered congruence `ChainRel`, and chain category `ChainCat P` with universal lifting and functoriality `chainCatFunctor`. |
| §5 Chained projection categories | `Papers/arxiv_2411_06633/ChainedProjectionCategory.lean` | `WeakProjCat`, `ProjCat` (`(C1)`) and `PCCat`, evaluation maps `EvalMap` and `WeakChainedProjCat` / `WCPCCat`, auxiliary projections `projE`–`projFFinal` (`lem:ef`), morphisms `lamMor`/`rhoMor`, `ChainedProjCat` (`(C2)`) and `CPCCat`, and functor `bCFunctor : DRCCat ⥤ CPCCat` (`thm:Cfunctor`). |
| §§6–7 Category isomorphism | `Papers/arxiv_2411_06633/Correspondence.lean` | Product `cpcMul` on a chained projection category, associativity `cpcMul_assoc` (`lem:abc`), associated DRC-semigroup `drcOfCPC` (`thm:S`), functor `bSFunctor : CPCCat ⥤ DRCCat` (`thm:Sfunctor`), round-trip equalities `drcChainedProjCat_drcOfCPC` (`prop:CoS`) and `drcOfCPC_drcChainedProjCat` (`prop:SoC`), and strict category isomorphism `bCFunctor_comp_bSFunctor` / `bSFunctor_comp_bCFunctor` / `drcEquivCPC` (`thm:iso`). |
| §§8.1–8.2 Free projection-generated DRC-semigroups | `Papers/arxiv_2411_06633/FreeDRCSemigroup.lean` | Presented semigroup `FreeDRC P` ($\mathbb{F}(P)$) and transformation-pair semigroup `FundDRC P` ($\mathbb{M}(P)$), path normal forms (`lem:wp`, `lem:whpq`, `lem:wprest`, `lem:wpwq`), `thm:FPMP`, functor `freeDRCFunctor : PACat ⥤ DRCCat`, universal property `existsUnique_freeDRCLift` (`prop:free2`), and adjunction `freeDRCAdjunction : freeDRCFunctor ⊣ projAlgFunctor` with `CategoryTheory.Coreflective freeDRCFunctor` (`thm:free`). |
| §8.3 Fundamental projection-generated DRC-semigroups | `Papers/arxiv_2411_06633/FundamentalDRCSemigroup.lean` | `DRCCongruence`, maximum projection-separating congruence `muCongruence` and characterizations via $\Theta_a, \Delta_a$ and $\vartheta_a, \vardelta_a$ (`prop:muS`), projection-product formulas (`lem:Thppp`), and uniqueness up to isomorphism of $\mathbb{M}(P) \cong \mathbb{F}(P)/\mu_{\mathbb{F}(P)}$ (`thm:fund`). |
| §9.1 Matrix monoids & counterexamples | `Papers/arxiv_2411_06633/MatrixExamples.lean` | Characterizations of Green's relations $\mathcal{L}, \mathcal{R}, \mathcal{J}, \mathcal{D}$ and regularity on `Matrix n n R`, Moore–Penrose DRC operators, and concrete $2 \times 2$ and $3 \times 3$ real matrix witnesses. |
| §§9.2–9.3 Regular $*$- and $*$-regular semigroups | `Papers/arxiv_2411_06633/StarSemigroups.lean` | `StarRegularSemigroup`, equivalence of Drazin's $\mathcal{H}$-condition with Moore–Penrose laws, `SRSCat`/`RSSCat`, Jones' construction `starRegToDRC` (`thm:Jones`), non-fullness of `srsToDRCFunctor` on `ZMod 3`, full and faithful embedding `rssToDRCFunctorFullyFaithful`, symmetry $\theta_p = \delta_p$, `prop:pthq`, and Imaoka's axioms `ImaokaProjAlg` (`(P1')`–`(P5')`). |
| §9.4 Chained projection categories of $*$-regular semigroups | `Papers/arxiv_2411_06633/StarProjectionCategory.lean` | Groupoid structure `starRegGroupoid` on $\mathcal{C}(\mathbb{I}(S))$, order coincidence $\le_l = \le_r$ on regular $*$-semigroups, down-set order isomorphisms and involution duality (`prop:*3`), `(G1b)`, and $b$-linked pair simplifications (`IsLinkedPair`). |
| §10.1 Ehresmann semigroups | `Papers/arxiv_2411_06633/EhresmannSemigroup.lean` | `EhresmannSemigroup`, 4-way commuting-projection equivalence `proj_comm_tfae` (`prop:pqqp`, `cor:pqqp`), meet-semilattice `Proj S`, discrete chain category equivalence `ehresmannChainCatEquiv`, order commutation `ehresmann_leql_comp_leqr_eq`, Lawson's order `ehresmannLE`, and simplified product `ehresmann_cpcMul_eq_comp`. |
| §10.2 DRC-restriction semigroups & Fig. 1 | `Papers/arxiv_2411_06633/DRCRestrictionSemigroup.lean` | `DRCRestrictionSemigroup`, Die–Wang characterization `drcRestriction_iff_leql_iff_leqr`, equivalence `drcrEquivOrderedCPC`, down-set projection-algebra isomorphisms `vtMapPAEquiv`/`vdMapPAEquiv`, $b$-linked pair simplifications, 4-element non-symmetric witness `NonSymmDRCRest`, and Figure 1 hierarchy (`RestrictionSemigroup`, `regularStarToDRCRestriction`, `inverseToRestriction`, and strictness witnesses). |
