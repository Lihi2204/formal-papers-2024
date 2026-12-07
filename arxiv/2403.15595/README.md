# `arxiv-2403.15595` — Connectivity Degrees of Complements of Closed Sets in Continua

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, theorems, propositions, corollaries, and
continuum-theoretic examples in:

> Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
> continua*, `arXiv:2403.15595v1` (`2024-03-22`, staged compiled TeX
> `main.tex`, lines `1–1124` ending at `\end{document}`).

All paper-specific declarations live inside `namespace Papers.arxiv_2403_15595` and build upon
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including
`PaperLib.Topology.Connected.{Continuum,BoundaryBumping,TopologicalArc,ArcCharacterization,PseudoArcCircle}`,
`PaperLib.Topology.Dimension.{InductiveDimension,ZeroDimensional,CantorManifold}`,
`PaperLib.Topology.Hyperspace.{Vietoris,FiniteSubset}`,
`PaperLib.Dynamics.Ergodic.DyadicSolenoid`, and
`PaperLib.AlgebraicTopology.SingularHomology.Suspension`).

## Formalization Notes

Source file: `main.tex` (Mauricio Chacón-Tirado, César Piceno,
*Connectivity degrees of complements of closed sets in continua*, `arXiv:2403.15595v1`,
`2024-03-22`, compiled lines `1–1124` ending at `\end{document}`).

All five discrepancies below are verified with compiling counterexamples on canonical carriers in
[`Errata.lean`](Papers/arxiv_2403_15595/Errata.lean) (and
[`SectionFiveExamples.lean`](Papers/arxiv_2403_15595/SectionFiveExamples.lean) for `CantorCircleBouquet`)
alongside amended statements across the main formalization.

---

### Discrepancy 1: Verbal Definition of a Continuum Omits Connectedness (Section 2, `main.tex:86`)

1. **Source location (`main.tex`, Section 2, line `86`)**:
   > A *continuum* is a compact space with more than one point.

2. **Mathematical explanation**:
   As written, line `86` omits connectedness (`ConnectedSpace X`), which is standard in continuum
   theory and silently required throughout the paper—for instance, in `subcontinuaHyperspace`
   containing $X$ (`C(X)`), in Theorem 3.1 ($X \notin M(X)$, singletons lying in $M(X)$), and in
   Theorem 3.12 (`ncHyperspace` / `IsDegQ7`). Without connectedness, the discrete two-point space
   `Bool` is compact and nontrivial, yet fails to be connected, fails to lie in its own subcontinua
   hyperspace, fails `IsDegQ7 Bool 1`, and has singletons with nonempty interior
   (`{true} ∉ meagerCompacts Bool`). Throughout the formalization, continua carry explicit
   `[CompactSpace X] [ConnectedSpace X]` (and `[Nontrivial X]` when nondegeneracy is needed) via
   `TopologicalSpace.IsContinuum`.

3. **Compiling Lean counterexamples (`Errata.lean`)**:
   - `bool_compact_nontrivial_not_connected`
   - `bool_not_isContinuum_univ`
   - `top_notMem_subcontinuaHyperspace_bool`
   - `bool_not_isDegQ7_one`
   - `true_notMem_meagerCompacts_bool`
   - `true_mem_ccHyperspace_one_bool`

---

### Discrepancy 2: Coordinate Typo `(-1, 0)` for `(0, -1)` (`main.tex:509`, referencing Example 3.9)

1. **Source location (`main.tex`, Section 3, line `509`)**:
   > In Example 3.9, if $A = \{(-1, 0)\}$, the set $X - A$ has $1$ component.
   > However, although $A$ belongs to $NWC_3(X), NB_3(X), NB_2^*(X), S_2(X)$ and $NSC_2(X)$, it
   > does not belong to $NWC_1(X), NB_1(X), NB_1^*(X), S_1(X)$, or $NSC_1(X)$.

2. **Mathematical explanation**:
   In the two-sided topologist's sine curve
   $$X = \{(x, \sin(1/x)) : x \in [-1, 0) \cup (0, 1]\} \cup (\{0\} \times [-1, 1]),$$
   the point on the curve at $x = -1$ is $(-1, \sin(-1)) = (-1, -\sin 1)$ where $\sin 1 > 0$, so
   $(-1, 0) \notin X$. The intended endpoint of the limit segment $\{0\} \times [-1, 1]$ is
   $(0, -1) \in X$, whose complement in $X$ is connected (`1` component) and indeed lies in
   $NWC_3(X), NB_3(X), NB_2^*(X), S_2(X), NSC_2(X)$ while lying outside $NSC_1(X)$ (and hence
   outside $NWC_1(X), NB_1(X), NB_1^*(X), S_1(X)$) and outside $CC_n(X)$ for every $n$.

3. **Compiling Lean counterexamples and amended theorem (`Errata.lean`, `SectionThreeExamples.lean`)**:
   - Counterexample to `(-1, 0) ∈ dosenosSet`: `neg_one_zero_notMem_dosenosSet` (along with
     `zero_neg_one_mem_dosenosSet` and `neg_one_sin_neg_one_mem_dosenosSet`).
   - Amended statement at `dosenosBotLimit = (0, -1)`:
     `dosenosBotLimit_remark_counterexample` (`SectionThreeExamples.lean`).

---

### Discrepancy 3: Reverse Deduction Step in Proof of Lemma 3.19 (`main.tex:606`)

1. **Source location (`main.tex`, Section 3, line `606`)**:
   > Choose $B \in F_n(X)$ such that $B$ intersects each component of $X - A$. Let $y \in X - A$,
   > let $V_y \subset X - A$ be a closed neighborhood of $y$ and let $U = X - (V_y \cup B)$. Since
   > $A \subset U$, there exists $V$ open such that $A \subset V \subset U$ and $X - V \in C_n(X)$,
   > which implies that the component $D$ of $X - V \subset X - A$ containing $y$ is a continuum
   > such that $B \cap D \neq \emptyset$ and $y \in \operatorname{int}(D)$.

2. **Mathematical explanation**:
   Although the statement of Lemma 3.19 itself is true, the single-choice step in line
   `606` does not hold as written: choosing $B \in F_n(X - A)$ first and then taking $V \subset U =
   X - (V_y \cup B)$ with $X - V \in C_n(X)$ does not guarantee that the component $D$ of $X - V$
   containing $y$ meets $B$. On $X = [0, 1]$ with $n = 2$, $A = \{0, 1\}$, $B = \{1/2\}$, $y = 1/3$,
   $V_y = [1/4, 5/12]$, and $U = X \setminus (V_y \cup B)$, taking $V = U$ gives an open
   neighborhood $A \subset V \subset U$ whose complement $X \setminus V = V_y \cup \{1/2\}$ has $2$
   components, yet the component of $X \setminus V$ containing $y$ is $V_y$, which is disjoint from
   $B$. The statement of Lemma 3.19 is proved faithfully in `ComponentsAndNBO.lean`
   (`lemacc`) by applying the boundary-bumping theorem inside a compact neighborhood of $y$ in
   $X - A$ (or choosing $B$ carefully from the $n$ open-separated regions / component intersections).

3. **Compiling Lean counterexamples and repaired proof (`Errata.lean`, `ComponentsAndNBO.lean`)**:
   - `lemacc_reverse_A_satisfies_open_shrink` (showing `A = {0, 1}` satisfies the hypothesis)
   - `lemacc_reverse_step_counterexample` (showing `V = U` satisfies `A ⊆ V ⊆ U` and `≤ 2`
     complement components while `Disjoint B (connectedComponentIn Vᶜ y)`)
   - True theorem proved unconditionally: `lemacc` (`ComponentsAndNBO.lean`).

---

### Discrepancy 4: Ambient-Interior Boundary Reading in `CC_n^k` (`main.tex:657`)

1. **Source location (`main.tex`, Section 3, line `657`)**:
   > For each $k \in \mathbb N$, define $CC_n^k$ as the union of all the sets
   > $\langle U_1, \ldots, U_m \rangle \subset 2^X$ with $m \in \mathbb N$, $U_i$ non-empty and
   > open in $X$, $\operatorname{diam}(U_i) < \frac{1}{k}$ for each $i$, such that there exists
   > $B \in F_n(X)$ satisfying that for every $z \in X - \bigcup_{i=1}^m U_i$, there exists a
   > continuum $D \subset X - \bigcup_{i=1}^m U_i$ such that $z \in \operatorname{int}(D)$ and
   > $B \cap D \neq \emptyset$. It holds that $CC_n(X) = \bigcap_{k=1}^\infty CC_n^k$.

2. **Mathematical explanation**:
   If $\operatorname{int}(D)$ in line `657` is read literally as the ambient interior
   $\operatorname{int}_X(D)$ in $X$, then every frontier point $z \in \partial(X - \bigcup_{i=1}^m
   U_i)$ cannot belong to $\operatorname{int}_X(D)$ for any $D \subset X - \bigcup_{i=1}^m U_i$.
   Hence for every connected $X$ and every $k \ge 2$ on $X = [0, 1]$, any cover $U_1, \dots, U_m$
   of $A = \{0\}$ by open sets of diameter $< 1/k \le 1/2$ has a nonempty proper closed complement
   $E = [0, 1] \setminus \bigcup U_i$ whose frontier cannot lie in ambient $\operatorname{int}(D)$,
   making $CC_n^k$ fail at $\{0\} \in CC_1([0, 1])$. Interpreting $\operatorname{int}(D)$ as the
   subspace interior inside $E = X - \bigcup_{i=1}^m U_i$ (meaning $X - \bigcup_{i=1}^m U_i$ is
   $n$-$Q1$, or $D$ meets $B$ in a neighborhood relative to $E$) makes $CC_n^k$ open in $2^X$ and
   yields the exact equality $CC_n(X) = \bigcap_{k=1}^\infty CC_n^k$.

3. **Compiling Lean counterexamples and repaired proof (`Errata.lean`, `BorelClasses.lean`)**:
   - Literal ambient-interior predicate and counterexamples: `IsLiteralCCk`,
     `exists_mem_not_mem_interior_subset_of_isClosed`, `not_isLiteralCCk_zero_unitInterval_of_le`,
     `not_isLiteralCCk_zero_unitInterval_inv`, `zero_mem_ccHyperspace_one_and_not_isLiteralCCk`.
   - Faithful proof under subspace interior in `X \ ⋃ i, U i`: `ccOpenSlice`,
     `isOpen_ccOpenSlice`, `ccHyperspace_eq_iInter_ccOpenSlice`, `isGDelta_ccHyperspace`.

---

### Discrepancy 5: Aposyndesis *at* vs. *with respect to* $[\mathcal{C} \times \{q\}]$ in Example 5.16 (`main.tex:973–975`)

1. **Source location (`main.tex`, Section 5, lines `973–975`)**:
   > Let $\mathcal C$ be the Cantor set, $Z = \mathcal C \times \mathcal S^1$ and
   > $X = Z/(\mathcal C \times \{q\})$, where $q \in \mathcal S^1$. Note that $X$ is not
   > aposyndetic at $[\mathcal C \times \{q\}]$, hence $X$ is not aposyndetic.

2. **Mathematical explanation**:
   Using the paper's own definitions from Section 2 (`main.tex:89–92`), $X$ *is* aposyndetic at
   the collapsed basepoint $p_0 = [\mathcal{C} \times \{q\}]$: for every $y \in X \setminus \{p_0\}$,
   writing $y = [(c_0, z_0)]$ with $z_0 \neq q$, one can choose a closed arc $J \subseteq
   \mathcal{S}^1 \setminus \{z_0\}$ containing $q$ in its interior in $\mathcal{S}^1$, and then
   the image $B$ of $\mathcal{C} \times J$ in $X$ is a subcontinuum of $X$ whose interior contains
   $p_0$ and avoids $y$. What fails at $p_0$ is aposyndesis *with respect to* $\{p_0\}$ (since
   for any $y = [(c_0, z_0)]$ with $z_0 \neq q$, every subcontinuum containing $y$ in its interior
   must intersect $\mathcal{C} \times \{q\}$ and hence contain $p_0$), which still implies that $X$
   is not globally aposyndetic.

3. **Compiling Lean witness and corrected statement (`SectionFiveExamples.lean`)**:
   - Positive aposyndesis at `cantorCircleBase`: `isAposyndeticAt_cantorCircleBase`.
   - Exact non-aposyndesis *with respect to* `{cantorCircleBase}` and non-aposyndesis of
     `CantorCircleBouquet`: `cantorCircleBouquet_singletons_eq`.

---

### Minor Source Typos Adjusted During Formalization

- **`main.tex:812` (Proposition 4.7 item 2)**: Prints `$f^{-1}_n(A) \in NBO_n(X)$` with an
  extraneous subscript `n` on `$f^{-1}$`; formalized cleanly as `preimageNonemptyCompacts ... A ∈
  nboHyperspace X n` (`monopen_nbo` in `ContinuousMaps.lean`).
- **`main.tex:1023` (Theorem 5.20, Claim 3 proof)**: Writes `$B = X$` when `$A = X$` is intended,
  and treats `$K - A \neq \emptyset$` (as well as `$K_E - A, K_F - A \neq \emptyset$` in Claim 4)
  implicitly; both are resolved rigorously via boundary bumping in `IrreducibleContinua.lean`
  (`nwccc_claim3`, `nwccc_claim4`).

## Source & Attribution

- **Title**: *Connectivity degrees of complements of closed sets in continua*
- **Author(s)**: Mauricio Chacón-Tirado, César Piceno
- **Copyright**: Copyright © 2024 Mauricio Chacón-Tirado, César Piceno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15595 (`arXiv:2403.15595v1`, version `v1`, `2024-03-22`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: Covers every formalizable definition, lemma, proposition, theorem,
  corollary, and concrete counterexample in Sections 2–5 of `main.tex`, including the three
  theorems on the Bing–Jones circle of pseudo-arcs (Example 3.17:
  `circleOfPseudoArcsFiber_mem_ccHyperspace_one`,
  `notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs`, and
  `exists_ssubset_fiber_notMem_hyperspaces_circleOfPseudoArcs`, via
  `PaperLib.Topology.Connected.PseudoArcCircle`, citing Bing–Jones 1959) together with an explicit
  companion counterexample on `OneSidedSine` (`oneSidedSine_intaba_counterexample_cc_nwc_nb`) in
  `SectionThreeExamples.lean`.
- **Boundary items in `main.tex`**:
  - Open problems raised by the authors (Question 3.3 at `L374–376`, Question 3.10 at
    `L455–457`, Question 5.4 at `L865–867`, and the open `NBO_n` question for monotone maps at
    `L800`) are open questions rather than claims to prove.
  - External literature remarks citing earlier non-Borel/separation constructions in Bobok–Pyrih–Vejnar
    (2016) and Escobedo–Estrada-Obregón–Sánchez-Martínez (2017) (`main.tex` Note 3.4 at `L384–386`
    second sentence and Remark `L683`) are background citations outside the paper's own proofs;
    all four strict inclusions `CC₁ ⊂ NBO₁`, `NB₁ ⊂ NB₁*`, `NBO₁ ⊂ NB₁*`, and
    `⋃_{n ≥ 1} NWC_n ⊂ NB₁` explicitly verified via the paper's spaces are proved in
    `SectionThreeExamples.lean`.
- **Source discrepancies**: Five statement and proof discrepancies identified during formalization
  (connectedness omitted in the verbal definition of continuum; coordinate typo `(-1, 0)` vs
  `(0, -1)` in Remark `L509`; reverse-step gap in the proof of Lemma 3.19; ambient-interior
  boundary issue in the literal reading of `CC_n^k`; and aposyndesis *at* vs. *with respect to*
  `[\mathcal{C} \times \{q\}]` in Example 5.16) are documented with compiling counterexamples/witnesses
  and sharp amended theorems in `## Formalization Notes`, `Errata.lean`, and
  `SectionFiveExamples.lean`.

## Axioms

- All 17 modules outside `SectionThreeExamples.lean`—as well as the `OneSidedSine` companion
  (`oneSidedSine_intaba_counterexample_cc_nwc_nb`) and all non-`CircleOfPseudoArcs` results in
  `SectionThreeExamples.lean`—compile strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Three secondary worked-example declarations for Example 3.17 in `SectionThreeExamples.lean`
  (`circleOfPseudoArcsFiber_mem_ccHyperspace_one`,
  `notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs`, and
  `exists_ssubset_fiber_notMem_hyperspaces_circleOfPseudoArcs`) additionally use the peer-reviewed
  `PaperLib` megatheorem `TopologicalSpace.exists_circleOfPseudoArcs` (R. H. Bing and F. B. Jones,
  *Another homogeneous plane continuum*, Trans. Amer. Math. Soc. 90 (1959), 171–192) via
  `PaperLib.Topology.Connected.PseudoArcCircle`, as recorded in `formalization.yaml`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2403_15595/Defs.lean) | Hyperspaces (`meagerCompacts`, `compactsLeComponents`, `subcontinuaHyperspace`, `zeroDimCompacts`, `finiteSubsetsHyperspace`, `singletonsHyperspace`), connectivity degrees `IsDegQ1`–`IsDegQ7` & `IsDegQo`, hyperspaces `ccHyperspace`–`ncHyperspace`, `ccClosedHyperspace`, aposyndesis, semi-local connectivity, decomposability, irreducibility, and `P1`–`P5`. |
| [`DegreeImplications.lean`](Papers/arxiv_2403_15595/DegreeImplications.lean) | Degree monotonicity in `n`, Figure 1 implications, `n = 1` characterizations of `IsDegQ7`/`IsDegQ2`, and homeomorphism invariance. |
| [`SubspaceDegrees.lean`](Papers/arxiv_2403_15595/SubspaceDegrees.lean) | Open-subset bridges (`isDegQ*_subtype_iff_of_isOpen`), decomposable/indecomposable characterization, and `unitInterval` non-vacuity checks. |
| [`GeneralProperties.lean`](Papers/arxiv_2403_15595/GeneralProperties.lean) | Section 3 theorems: `contentions`, `colocalclosed`, `lemaCCn`, `foreachcomp`, `equivcomp`, `nmenorquem`, `laultimaref`, `h1_eq_nc1`, and `ccnncn_tfae`. |
| [`ComponentsAndNBO.lean`](Papers/arxiv_2403_15595/ComponentsAndNBO.lean) | `P1`–`P5` & meager-hyperspace coincidences, `intaba`, `lemanbo`, `lemacc`, and `component`. |
| [`BorelClasses.lean`](Papers/arxiv_2403_15595/BorelClasses.lean) | Vietoris basis (`isTopologicalBasis_vietorisBasic`), $G_\delta$ membership of $M(X)$, $CC_n(X)$, $NBO_n(X)$, $S_n(X)$, $NSC_n(X)$, and their intersections with $M(X)$. |
| [`ContinuousMaps.lean`](Papers/arxiv_2403_15595/ContinuousMaps.lean) | Section 4 preservation theorems: `casiApertura`, `ontomapimplication`, `weaker`, `mono`, and `monopen`. |
| [`Errata.lean`](Papers/arxiv_2403_15595/Errata.lean) | Concrete compiling counterexamples for compiled-source discrepancies 1–4 (`Bool`, `dosenosSet`, `unitInterval` at `lemacc`, and `IsLiteralCCk`). |
| [`ExampleSpaces.lean`](Papers/arxiv_2403_15595/ExampleSpaces.lean) | Planar/complex continua: `HarmonicFan`, `ShrinkingFan`, `OneSidedSine`, `Dosenos` set, and `SpiralCircle`. |
| [`SolenoidAndCantorSpaces.lean`](Papers/arxiv_2403_15595/SolenoidAndCantorSpaces.lean) | `composant` API, Baire category proofs for indecomposable continua, `dyadicSolenoid`, `IsKelleySpace`, `CantorSuspension`, `CantorCircleBouquet`, and `KnasterBuckethandle`. |
| [`HyperspaceRelations.lean`](Papers/arxiv_2403_15595/HyperspaceRelations.lean) | Section 5 relations: `equivalencia`, `semiloc`, `apossemi`, `ncccc`, `semilocallyn`, `ccnncnaposyndetic`, `localyconnect`, `localyconnectn`, `nbStar_one_of_nsc_one_of_isAposyndeticAtWith`, and `indecompo`. |
| [`IrreducibleContinua.lean`](Papers/arxiv_2403_15595/IrreducibleContinua.lean) | Section 5 irreducible-continuum results: `caracterizacionarco`, `respuestaparcial1`, `nwccc` (Claims 1–4), `ultimoteorema`, `nbcc`, and local connectivity at $p$. |
| [`SectionThreeExamples.lean`](Papers/arxiv_2403_15595/SectionThreeExamples.lean) | `1`-$Qo$ vs `1`-$Q3$ independence, strict inclusions (`HarmonicFan`, `dyadicSolenoid`), `Dosenos` (Example 3.9, `L509`), `CircleOfPseudoArcs`, and `OneSidedSine` companion. |
| [`SectionFiveExamples.lean`](Papers/arxiv_2403_15595/SectionFiveExamples.lean) | Section 5 counterexamples and witnesses: `SolenoidWedge` (`L880`), `ShrinkingFan`, `CantorCircleBouquet` (including `isAposyndeticAt_cantorCircleBase`), `dyadicSolenoid` (`L996`), `OneSidedSine` (`L1034`), and `SolenoidWithTail` (`L1060`). |
| [`CantorSuspensionExample.lean`](Papers/arxiv_2403_15595/CantorSuspensionExample.lean) | `CantorSuspension` (`L858`): mutual aposyndesis, Kelley's property, `NC₁ ∖ NB₁` 2-point set, and singleton coincidences. |
| [`HarmonicCylinderExample.lean`](Papers/arxiv_2403_15595/HarmonicCylinderExample.lean) | `HarmonicCylinder` (`L955`): non-aposyndesis and non-semi-local connectivity at the collapsed vertex vs $D_0(X)$ coincidence via 2D Cantor-manifold non-separation. |
| [`MappingExamples.lean`](Papers/arxiv_2403_15595/MappingExamples.lean) | Shared `FlapSpace` quotient construction and `SolenoidFlap` counterexamples. |
| [`SpiralAndKnasterLiftExamples.lean`](Papers/arxiv_2403_15595/SpiralAndKnasterLiftExamples.lean) | `SpiralFlap` counterexample and `KnasterLift` non-preservation of `NBO₁` under surjections (`L765–767`). |

## Source Correspondence Table

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2403_15595.*`) | Notes |
|:--- |:--- |:--- |
| Section 2 (`L84–95`), Continuum & aposyndesis definitions | `IsAposyndeticAtWith`, `IsAposyndeticWith`, `IsAposyndeticAt`, `IsAposyndetic`, `IsMutuallyAposyndetic`, `IsIndecomposableSpace`, `IsDecomposableSpace`, `IsIrreducibleAbout`, `IsIrreducibleBetween`, `IsIrreducibleContinuum`, `IsContinuumwiseConnected`, `IsContinuum` | Uses `PaperLib.Topology.Connected.IsContinuum` (including connectedness; see `## Formalization Notes`). |
| Section 2 (`L100–122`), Hyperspaces & Vietoris basis | `meagerCompacts`, `compactsLeComponents`, `subcontinuaHyperspace`, `zeroDimCompacts`, `finiteSubsetsHyperspace`, `singletonsHyperspace`, `isClosed_vietorisBasic_of_isClosed`, `isTopologicalBasis_vietorisBasic` | Built on `NonemptyCompacts X` and `PaperLib.Topology.Hyperspace.{Vietoris,FiniteSubset}`. |
| Definition 2.1 (`L131–163`) & Note 2.2 (`L165–167`, Fig. 1) | `IsDegQ1`–`IsDegQ7`, `IsDegQo`, `IsDegQ*.mono`, `IsDegQ1.isDegQ2`, ..., `IsDegQ1.isDegQo`, `IsDegQo.isDegQ4`, `IsDegQ4.isDegQ3_succ`, `IsDegQ6.isDegQ7` | Complete implication graph and homeomorphism transfers `isDegQ*_congr`. |
| Definition 2.3 (`L281–306`) & I–VIII (`L310–323`) | `ccHyperspace`, `nwcHyperspace`, `nbHyperspace`, `nboHyperspace`, `nbStarHyperspace`, `shoreHyperspace`, `nscHyperspace`, `ncHyperspace`, `nonCutHyperspace` | Indexed uniformly via `NonCutFamily`. |
| Note 2.4 (`L325–327`) & Note 2.5 (`L329–331`) | `singleton_mem_*_iff_isP*Point`, `definicionesmagras`, `meagerNwc_eq`–`meagerNc_eq` | $P_1$–$P_5$ and meager hyperspace characterizations (`n = 1`). |
| Theorem 3.1 (`L350–358`) | `contentions`, `contentions_chain`, `nonCutHyperspace_subset_succ`, `nbStarHyperspace_subset_nbHyperspace_succ` | All four numbered inclusions and monotone chain. |
| Example 3.2 (`L367–371`) | `HarmonicFan`, `harmonicFanMidLimit_mem_nboHyperspace_one`, `harmonicFanMidLimit_notMem_nbHyperspace_one` | Also gives `NBO₁ \ NB₁` separation and `1`-`Qo` vs `1`-`Q3` independence (`exists_isDegQo_not_isDegQ3_one`). |
| Note 3.4 (`L384–386`, strict inclusions from paper spaces) & Fig. 1 (`L276`) | `exists_isDegQo_not_isDegQ3_one`, `exists_isDegQ3_not_isDegQo_one`, `ccHyperspace_one_ssubset_nboHyperspace_one_harmonicFan`, `nbHyperspace_one_ssubset_nbStarHyperspace_one_harmonicFan`, `nboHyperspace_one_ssubset_nbStarHyperspace_one_dyadicSolenoid`, `iUnion_nwcHyperspace_ssubset_nbHyperspace_one_dyadicSolenoid` | Inclusions verified via `HarmonicFan` and `dyadicSolenoid`; prior external examples in `L384–386` noted in Scope. |
| Definition 3.5 (`L388–392`) & Theorem 3.6 (`L394–400`) | `ccClosedHyperspace`, `colocalclosed_subset`, `colocalclosed` | Exact equality `ccClosedHyperspace X = ⋃ n ≥ 1, ccHyperspace X n`. |
| Lemma 3.7 (`L427–433`) & Theorem 3.8 (`L436–441`) | `lemaCCn`, `nmenorquem` | Connected-complement collapse and downward equality propagation. |
| Example 3.9 (`L445–448`) & Remark `L509` | `Dosenos`, `dosenos_degree_one_equalities`, `dosenos_hyperspace_ne_of_ge_two`, `dosenos_hyperspace_ne_of_ge_three`, `dosenosBotLimit_remark_counterexample` | Uses `(0, -1)` instead of `(-1, 0)` in `L509` (see `## Formalization Notes`). |
| Theorem 3.11 (`L461–468`), Theorem 3.12 (`L471–477`) | `foreachcomp`, `laultimaref` | Component reduction of $CC_n$ and $\bigcup_n CC_n = \bigcup_n H_n$ implication. |
| Theorem 3.13 (`L480–507`) | `equivcomp` | Exact $n$-component decomposition iff for all eight families `NonCutFamily`. |
| Theorem 3.14 (`L512–517`) & Corollary 3.15 (`L528–537`) | `h1_eq_nc1`, `ccnncn_tfae_four`, `ccnncn_tfae` | Full 5-way TFAE characterization. |
| Theorem 3.16 (`L541–564`) | `intaba_nbo`, `intaba_nbStar`, `intaba_shore`, `intaba_nsc`, `intaba_nc`, `intaba` | Monotonicity between `interior A` and `A` for `NBO_n`, `NB_n*`, `S_n`, `NSC_n`, `NC_n`. |
| Example 3.17 (`L568–570`) | `circleOfPseudoArcsFiber_mem_ccHyperspace_one`, `notMem_nbHyperspace_one_of_ssubset_fiber_circleOfPseudoArcs`, `exists_ssubset_fiber_notMem_hyperspaces_circleOfPseudoArcs`, `oneSidedSine_intaba_counterexample_cc_nwc_nb` | Uses `TopologicalSpace.exists_circleOfPseudoArcs` on `CircleOfPseudoArcs`, plus an unconditional `OneSidedSine` companion. |
| Proposition 3.18 (`L573–596`) & Claim (`L583`) | `exists_compactsLeComponents_dense_continuumThickening`, `lemanbo`, `lemanbo_compactsLeComponents` | Finite-open characterization of `NBO_n`. |
| Lemma 3.19 (`L600–607`) | `lemacc`, `lemacc_compactsLeComponents` | Open-shrinking characterization via boundary bumping (proof note in `## Formalization Notes`). |
| Theorem 3.20 (`L610–630`) | `component_cc`, `component_nwc`, `component_nc`, `component`, `component_of_sUnion` | Inheritance by unions of components of $A$. |
| Example 3.21 (`L634–636`) & Example 3.22 (`L638–640`) | `SolenoidFlap`, `solenoidFlapCompactWithBase_component_notMem_nb`, `SpiralFlap`, `spiralFlapCompactWithBase_component_nbo_notMem_nsc` | Component counterexamples for `NB₁`, `NBO₁`, and `NSC₁`. |
| Proposition 3.23 (`L644–681`), Theorem 3.24 (`L695–700`), Corollary 3.25 (`L704–713`) | `isGDelta_hyperspaces`, `isGDelta_meagerCompacts`, `isGDelta_inter_meagerCompacts`, `isGDelta_meagerShore` | $G_\delta$ Borel class in compact metric spaces (ambient-interior note in `## Formalization Notes`). |
| Lemma 4.1 (`L722–727`), Proposition 4.2 (`L729–761`) | `casiApertura`, `ontomapimplication` (`ontomap_cc`–`ontomap_nc`) | Forward surjection preservation under `f⁻¹(A) ∈ H_n`. |
| Example 4.3 (`L765–767`), Proposition 4.4 (`L769–775`) | `KnasterLift`, `knasterLift_preimage_nbo_notMem_iUnion_nbo`, `exists_knasterLift_nbo_counterexample`, `weaker` | Surjective lift breaking `NBO_n` and open-surjection recovery `weaker`. |
| Proposition 4.5 (`L778–797`), Example 4.6 (`L801–804`), Proposition 4.7 (`L808–834`) | `mono`, `SolenoidFlap`, `solenoidFlap_monotone_preimage_notMem_nsc`, `monopen` | Monotone preimage preservation and counterexample to extending `mono` beyond `CC_n/NWC_n/NC_n`. |
| Theorem 5.1 (`L840–846`), Corollary 5.2 (`L848–854`) | `localyconnect`, `localyconnectn` | Locally connected continua satisfy `CC_n = NC_n`. |
| Example 5.3 (`L858–861`) | `CantorSuspension`, `isMutuallyAposyndetic_cantorSuspension`, `isKelleySpace_cantorSuspension`, `cantorSuspension_example` | Mutually aposyndetic Kelley continuum with `NC₁ ≠ NB₁` and `NC₁ ∩ F₁ = CC₁ ∩ F₁ = F₁`. |
| Note 5.5 (`L869–871`) & Example 5.6 (`L880–882`) | `indecompo`, `SolenoidWedge`, `solenoidWedge_example` | Indecomposable equality and decomposable wedge realizing `{X} = CC_n = NWC_n = NBO_n`. |
| Proposition 5.7 (`L888–893`), Example 5.8 (`L897–900`) | `equivalencia`, `ShrinkingFan`, `shrinkingFan_following_example` | `⋃ CC_i ⊆ SLC` and strictness via `F_ω`. |
| Theorem 5.9 (`L904–914`), Theorem 5.10 (`L918–927`), Corollaries 5.11–5.13 (`L929–948`) | `semiloc`, `apossemi`, `ncccc`, `semilocallyn`, `ccnncnaposyndetic` | Open continuumwise-connected components, aposyndesis iff semi-local connectivity, and `CC_n` characterization. |
| Example 5.14 (`L955–957`) | `HarmonicCylinder`, `harmonicCylinder_zeroDimCompacts_eq` | Non-aposyndetic continuum with `NC₁ ∩ D₀ = CC₁ ∩ D₀`. |
| Proposition 5.15 (`L963–969`) | `nbStar_one_of_nsc_one_of_isAposyndeticAtWith` | `NSC₁` + point aposyndesis implies `NB₁*`. |
| Example 5.16 (`L973–975`), Theorems 5.17–5.18 (`L979–990`), Example 5.19 (`L996–998`) | `CantorCircleBouquet`, `isAposyndeticAt_cantorCircleBase`, `cantorCircleBouquet_singletons_eq`, `caracterizacionarco`, `respuestaparcial1`, `dyadicSolenoid_singletons_example` | Aposyndetic at `cantorCircleBase` yet non-aposyndetic w.r.t. `{cantorCircleBase}` with `NC₁ ∩ F₁ = CC₁ ∩ F₁`, arc characterization on irreducible continua, and `NB₁` counterexample. |
| Theorem 5.20 (`L1004–1030`, Claims 1–4) & Example 5.21 (`L1034–1036`) | `nwccc_claim1`–`nwccc_claim4`, `nwccc`, `oneSidedSine_example` | `NWC₁ = CC₁` on irreducible continua and `n = 2` failure on `OneSidedSine`. |
| Theorem 5.22 (`L1038–1043`), Corollaries 5.23–5.24 & 5.26 (`L1045–1071`), Example 5.25 (`L1060–1062`) | `ultimoteorema`, `cc_one_of_nb_one_of_union_subcontinua`, `nbcc`, `SolenoidWithTail`, `solenoidWithTail_example`, `isLocallyConnectedAt_of_nb_one_of_isDecomposableSpace_of_isIrreducibleBetween` | Decomposable irreducible `NB₁ ⊂ NWC₁ = CC₁`, tail counterexample for irreducibility about a non-2-point set, and local connectivity at `p`. |
