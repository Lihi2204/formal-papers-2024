# Taut Functors and the Difference Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert Paré**, *"Taut functors and the difference operator"*,
`arXiv:2407.21129v1` (`https://arxiv.org/abs/2407.21129`), published in *Theory and Applications
of Categories* (2025), DOI `https://doi.org/10.70930/tac/6c9naj3e`.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and counterexamples
from the compiled TeX source (`Taut.tex`, `Introduction.tex`, and `Section1.tex`–`Section5.tex`;
`Abstract.tex` is an uncompiled file due to a case-sensitive `\input{abstract}` directive in
`Taut.tex`) are formalized in `namespace Papers.arxiv_2407_21129` and exported through
`Papers/arxiv_2407_21129.lean`.

Four minor statement discrepancies in `arXiv:2407.21129v1`—a missing monomorphism-preservation
hypothesis on $G$ in Proposition 1.1(3) (`Section1.tex:37–38`), a typographical $A^B$ for $X^B$
in Proposition 4.3 (`Section4.tex:165`), the strict inequality $\kappa_1 > 0$ omitting the
empty proper subset $\kappa_1 = 0$ in Section 4.3 (`Section4.tex:522, 544`), and summing over all
surjections rather than $S_m$-orbits in the explicit softening formula for $(\mathrm{Lan}_I F)(n)$
(`Section5.tex:391–406`)—are accompanied by explicit counterexample theorems and repaired
statements; see `## Formalization Notes` for details.

## Module Map

- **`Papers/arxiv_2407_21129.lean`**: Top-level umbrella module re-exporting all 24 modules below.

### Section 1: Taut Functors (`Section1.tex`)

- **`TautFunctors.lean`** (§§1.1–1.2): Definition of taut functors (`IsTaut`) and taut natural
  transformations (`IsTautNatTrans`, Definition 1); functorial closure properties
  (Proposition 1.1, Corollary 1.1, including the counterexample
  `exists_not_isTaut_whiskerRight_of_isTaut` and repair `IsTautNatTrans.whiskerRight`); categories
  `TautFunctorCat` and `TautFunctorFull`; limits and pullbacks of taut functors and
  transformations (Proposition 1.2, Corollary 1.2, Remark 1, Proposition 1.3, Proposition 1.4).
- **`ConfluentCategories.lean`** (§1.3, part 1): Confluent categories (`IsConfluent`); Theorem 1.1
  (`isConfluent_iff_colim_preserves_inverseImage`) with Lemmas 1.1 and 1.2; filtered, discrete, and
  single-object group instances and non-confluent counterexamples.
- **`TautColimits.lean`** (§1.3, part 2): Confluent colimits of taut functors and transformations
  (Propositions 1.5–1.7, Corollaries 1.3–1.4); coproducts (Proposition 1.8); connected-component sum
  decomposition (Proposition 1.9, Corollary 1.5); finite-constant cancellation (Proposition 1.10)
  and sharpness counterexamples.

### Section 2: Special Classes of Taut Functors (`Section2.tex`)

- **`PolynomialAndDividedPower.lean`** (§§2.1–2.2): Power, finitary polynomial, power series, and
  container polynomial functors (`CategoryTheory.PolynomialFunctor`, Propositions 2.1–2.3);
  Yoneda surjectivity characterization of taut polynomial morphisms (Proposition 2.4); group-action
  quotients, divided power series (Proposition 2.5), extended divided power series
  (Proposition 2.6), and generalized divided power series.
- **`FiniteSurjection.lean`** (§§2.3, 5.1–5.2 foundations): The skeletal category
  `FiniteSurjection` ($\mathbf{Surj}$) of finite cardinals and surjections, `SoftSpecies`, image
  factorizations, pullbacks of finite cardinals along injections, and the embedding
  `FiniteSurjection.ofBijection` from `TauCeti.FiniteBijection`.
- **`AnalyticFunctors.lean`** (§2.3): Joyal species (`Species`), symmetric tensor functors
  $X^A \otimes_G C$, classical analytic functors as left Kan extensions (Proposition 2.7),
  equivalence with extended divided power series (Proposition 2.8,
  `analyticFunctor_iff_extendedDividedPower`), and generalized analytic functors
  (Proposition 2.9, `generalizedAnalytic_iff_generalizedDividedPower`).
- **`ReducedPowers.lean`** (§2.4): Reduced power functors via filtered colimits
  (`reducedPowerColimit`) and filter germs (`reducedPowerGerm`), left exactness
  (`preservesFiniteLimits_reducedPowerColimit`, `preservesFiniteLimits_reducedPowerGerm`) and
  tautness (`isTaut_reducedPowerColimit`, `isTaut_reducedPowerGerm`, Proposition 2.10),
  non-analyticity for non-principal filters (Proposition 2.11), contravariant functoriality on
  filters (Proposition 2.12), monomorphism range lemma (Lemma 2.1), and the direct-image
  filter-preservation criterion for tautness (Proposition 2.13).
- **`TautMonads.lean`** (§2.5): Taut monads (`IsTautMonad`), the filter monad $\mathbb{F}$,
  Manes' characterization (`isTautMonad_iff_exists_taut_monadHom_filterMonad`), tautness of the
  ultrafilter monad $\beta$, free monoid monad, free commutative monoid monad, and covariant
  powerset monad $\mathbb{P}$ (along with pullback non-preservation of $\mathbb{P}$), and
  non-tautness of the free group, free abelian group, and double dualization monads
  (`doubleDualizationMonad`, `not_isTaut_doubleDualizationFunctor`,
  `not_isTautMonad_doubleDualizationMonad`).
- **`StarLattice.lean`** (§2.6, part 1): Prime chains $p_*$ (`primeStarSet`) and multiplicative
  star lattices $n_*$ (`NatStar`), with order isomorphisms for $1_*$, $p_*$,
  and $(m n)_* \cong m_* \times n_*$ (`natStarMulIso`), together with finite-ordinal product
  uniqueness (Proposition 2.18, `piFinOrd_orderIso_iff`, `natStar_orderIso_iff`).
- **`CombLattices.lean`** (§2.6, part 2): The closed $[0, 1]$-subset comb complete linear orders
  $L$ (`combLatticeL`) and $M$ (`combLatticeM`) (`Section2.tex:1731–1767`), their closedness and
  complete-lattice instances (`isClosed_combLatticeL`, `isClosed_combLatticeM`,
  `instCompleteLinearOrderCombLatticeL`, `instCompleteLinearOrderCombLatticeM`), and their
  non-isomorphism (`not_nonempty_orderIso_combLatticeL_combLatticeM`).
- **`CombDownsets.lean`** (§2.6, part 3): Construction of a bijection
  $\alpha \colon L \simeq M$ with pairwise order-isomorphic principal downsets
  $D(a) \cong D(\alpha(a))$ (`exists_bij_downset_combLatticeL_combLatticeM`,
  `Section2.tex:1743–1764`), yielding $L^X \cong M^X$ while $L \not\cong M$.
- **`DirichletFunctors.lean`** (§2.6, part 4): Complete-lattice exponential functors $L^X$
  (Proposition 2.14), normalized exponentials $L^{[X]}$ (Proposition 2.15), Dirichlet functors
  (Proposition 2.16), representation of natural transformations and taut transformations by
  top-preserving and bottom-reflecting sup-lattice morphisms (Proposition 2.17, Theorem 2.1),
  and lattice recovery from $L^{[X]} \cong M^{[X]}$ (Corollary 2.1) contrasted with
  $L^X \cong M^X$ for the comb lattices (`nonempty_iso_supExpFunctor_combLatticeL_combLatticeM`).
- **`DirichletZeta.lean`** (§2.6, part 5): Sequential Dirichlet functors, Dirichlet convolution of
  products (Proposition 2.19), the zeta functor $Z(X)$, and finite and infinite Euler product
  formulas (Proposition 2.20 and its initial-segment colimit form).

### Section 3: The Difference Operator (`Section3.tex`)

- **`DifferenceOperator.lean`** (§§3.1–3.2): Set-difference pullback lemma (Lemma 3.1),
  the difference functor $\Delta[F]$ and its tautness and sum decomposition (Proposition 3.1,
  Corollary 3.1, Proposition 3.2), basic identities (Propositions 3.3–3.6), commutation with
  confluent colimits (Theorem 3.1), the product rule (Theorem 3.2) and infinite-product formula
  (Theorem 3.3, `deltaPiIso`), and preservation of connected limits of taut transformations
  (Theorem 3.4, `deltaConnectedLimitIso`) with a pullback-failure counterexample.
- **`ChainRule.lean`** (§3.3, part 1): Failure of the naive chain rule on $X^2$, the lax chain rule
  comparison $\gamma \colon (\Delta G \circ F) \times \Delta F \to \Delta[G \circ F]$
  (Theorem 3.5, `chainRuleTrans`), non-monicity and non-tautness of the unrestricted
  comparison, naturality (Theorem 3.6), associativity and unit coherence (Theorem 3.7), and
  non-existence of a natural retraction.
- **`TangentFunctor.lean`** (§3.3, part 2): The tangent functor $D(F)(X, Y) = (FX, \Delta[F](X) \times Y)$
  on $\mathbf{Set} \times \mathbf{Set}$ and the lax monoidal functor structure on $D$ from
  composition to composition (Theorem 3.8, `tangentLaxMonoidalFunctor`).

### Section 4: Differences for the Special Classes (`Section4.tex`)

- **`DifferencesOfPowers.lean`** (§§4.1–4.2): Differences of powers, polynomials, power series, and
  finitary polynomials (Proposition 4.1), finite and infinite divided powers (Proposition 4.2,
  `deltaDividedPowerFinIso`, `deltaDividedPowerSeriesFunctorIso`, `deltaDividedPowerNatIso`),
  group-action quotients (Proposition 4.3, `deltaActionQuotientTransversalIso`,
  `not_iso_delta_actionQuotient_printed_rhs`), and closure of generalized and extended divided power
  series under $\Delta$.
- **`DifferencesOfAnalytic.lean`** (§4.3): Differences of finite symmetric tensors and analytic
  functors (Proposition 4.4 and its analytic-functor corollary), the proper-powerset groupoid coend
  formula (`deltaSymmetricTensorIsoCoend`), orbit/skeleton decompositions and complement quotients
  (`deltaSymmetricTensorIsoCoprodProdGroup`, `deltaSymmetricTensorIsoCoprodQuot`,
  `exists_orbitProperSubset_cardinal_zero_fst`, `not_iso_deltaSymmetricTensor_pos_fst`), and
  closure of generalized analytic functors under $\Delta$ (`generalizedAnalyticFunctor_delta_closed`).
- **`DifferencesOfReducedPowers.lean`** (§4.4): Partial-map and subset-equivalence models of
  $(X + 1)^{\mathcal{F}}$, restricted filters $\mathcal{F}_{A_0}$ and fiber identification
  (`reducedPowerShiftFiberIsoGerm`, `reducedPowerShiftFiberIsoColimit`), difference decomposition
  of $X^{\mathcal{F}}$ (`deltaReducedPowerGermIso`, `deltaReducedPowerColimitIso`), ultrafilter
  difference $\Delta[X^{\mathcal{U}}] \cong 1$ (`deltaReducedPowerUltrafilterIso`), the
  non-principal ultrafilter counterexample to constant-difference uniqueness, reduced power series
  and their $\Delta$-closure (`reducedPowerSeriesFunctor`, `deltaReducedPowerSeriesIso`,
  `reducedPowerSeries_delta_closed`), and principality of filters on finite sets.
- **`DifferencesOfMonads.lean`** (§4.5): Differences of the filter, proper-filter, ultrafilter, and
  covariant powerset monads ($\Delta[\mathbb{F}] \cong \mathbb{F}$,
  $\Delta[\mathbb{F}'] \cong \mathbb{F}$, $\Delta[\beta] \cong 1$,
  $\Delta[\mathbb{P}] \cong \mathbb{P}$), obstructions to $\Delta[T]$ carrying a taut monad
  structure, the tangent taut monad $D(T, \eta, \mu)$ on $\mathbf{Set} \times \mathbf{Set}$
  (`tangentMonad`, `isTautMonad_tangentMonad`), and equivalence of its Eilenberg–Moore category
  with unpacked tangent algebras (`tangentMonadAlgebraEquiv`).
- **`DifferencesOfDirichlet.lean`** (§4.6): Differences of sup-lattice exponentials (`deltaSupExpIso`)
  and normalized exponentials (`deltaNormExpIso`), closure of Dirichlet functors under $\Delta$
  (`dirichletFunctor_delta_closed`), join-irreducible top, finite ordinal, and prime formulas,
  and closure of sequential Dirichlet functors under $\Delta$
  (`sequentialDirichlet_delta_closed`).

### Section 5: A Newton Summation Formula (`Section5.tex`)

- **`IteratedDifferences.lean`** (§5.1): Set-indexed difference functors $D_A[F]$ as complemented
  taut subfunctors of $F \circ S_A$ (Proposition 5.1), additivity
  $D_A[D_B[F]] \cong D_{A + B}[F]$ (Proposition 5.2, `iteratedDiffIteratedIso`), identification with
  iterated differences $\Delta^n[F] \cong D_n[F]$ (Corollary 5.1), and the difference soft species
  functors $\Delta^*_A$ and $\Delta^* = \Delta^*_0$ (Proposition 5.3 and functoriality on taut
  transformations).
- **`SoftAnalyticFunctors.lean`** (§5.2, part 1): Soft analytic functors
  $\widetilde{G} = \mathrm{Lan}_J G$, explicit quotient and coend presentations,
  monic normal form and monomorphism preservation, softening of Joyal species
  (`softenSpeciesIsoQuot`, `softenSpeciesObjEquiv`, `softenSpeciesObjEquivOrbitQuot`,
  together with the counterexample `not_nonempty_equiv_softenSpecies_printed` for the printed
  un-orbited sum at `Section5.tex:391–406`), power series soft species, and tautness of
  $\widetilde{(-)}$ on objects and morphisms (`softAnalyticTautFunctor`).
- **`NewtonSummation.lean`** (§5.2, part 2): The Newton summation theorem—Part I
  (`newtonSummationUnitIso` : $G \cong \Delta^*[\widetilde{G}]$) and Part II
  (`softAnalyticDeltaStarAdjunction` : $\widetilde{(-)} \dashv \Delta^*$)—the Newton series
  convergence corollary for soft analytic, power series, and analytic functors
  (`newtonSeriesIsoOfSoftAnalyticIso`, `newtonSeriesObjIsoCoend`), and the infinite-power example
  identifying the Newton series of $X^A$ with the finite-image subfunctor `finImagePowerFunctor A`
  (`newtonSeriesPowerFunctorIsoFinImage`, `not_iso_newtonSeriesPowerFunctor_self_of_infinite`).

## Formalization Notes

**Paper**: Robert Paré, *Taut functors and the difference operator*, `arXiv:2407.21129v1`
(`https://arxiv.org/abs/2407.21129`), published in *Theory and Applications of Categories* (2025),
DOI `https://doi.org/10.70930/tac/6c9naj3e`.

All counterexamples and repaired statements below are formalized in `namespace Papers.arxiv_2407_21129`
under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing monomorphism-preservation hypothesis in Proposition 1.1(3) (`Section1.tex:37–38`)

- **Source statement (`Section1.tex`, lines 37–38, `arXiv:2407.21129v1`)**:
  Item (3) of Proposition 1.1 states that if $t \colon F \to G$ is a taut natural
  transformation and $H$ is a taut functor, then $Ht \colon HF \to HG$ is a taut natural
  transformation.
- **Explanation**:
  Definition 1 (`Section1.tex`, lines 17–24) defines a taut natural
  transformation $t \colon F \to G$ between arbitrary functors by requiring that for every
  monomorphism $m \colon X \rightarrowtail Y$, the naturality square $(t_X, F(m), G(m), t_Y)$ is a
  pullback, without assuming that $F$ or $G$ is taut or preserves monomorphisms. Because a taut
  functor $H$ only preserves inverse image diagrams (pullbacks along monomorphisms), applying $H$
  to that naturality square requires $G(m)$ (or $t_Y$) to be a monomorphism.
- **Counterexample**:
  `Papers.arxiv_2407_21129.exists_not_isTaut_whiskerRight_of_isTaut` (in
  `Papers/arxiv_2407_21129/TautFunctors.lean`) constructs functors $F, G \colon \mathbf{2} \to
  \mathbf{Set}$ between categories with all limits and colimits, a taut natural transformation
  $t \colon F \to G$, and the taut nonempty-subset functor
  $H = \mathcal{P}_{\neq \emptyset} \colon \mathbf{Set} \to \mathbf{Set}$ such that
  $Ht \colon HF \to HG$ is not taut.
- **Repair**:
  `Papers.arxiv_2407_21129.IsTautNatTrans.whiskerRight` proves that $Ht$ is taut whenever $G$
  preserves monomorphisms (`[G.PreservesMonomorphisms]`), which holds automatically when $G$ is
  taut by Proposition 1.1(1) (`Papers.arxiv_2407_21129.IsTaut.preservesMonomorphisms`).
  `Papers.arxiv_2407_21129.IsTautNatTrans.whiskerRight_of_mono_app` provides the companion
  criterion when $t$ has monic components (`[∀ X, Mono (t.app X)]`). Every downstream application
  of whiskering in `arXiv:2407.21129v1` has $G$ taut (or monomorphism-preserving) and holds
  without change.

---

### 2. Base-set typographical slip in Proposition 4.3 (`Section4.tex:161–170`)

- **Source statement (`Section4.tex`, line 165, `arXiv:2407.21129v1`)**:
  Proposition 4.3 displays
  $$\Delta[X^A / G] \cong \sum_{B \in S} A^B / \mathrm{Stab}(B),$$
  writing $A^B$ instead of $X^B$ on the right-hand side.
- **Explanation**:
  The proof (`Section4.tex`, lines 173–217) partitions $(X + 1)^A / G \setminus X^A / G$ over an
  orbit transversal $S$ of proper subsets $B \subsetneq A$ with summands $X^B / \mathrm{Stab}(B)$,
  whereas the displayed formula in the statement makes the right-hand side independent of $X$.
- **Counterexample**:
  `Papers.arxiv_2407_21129.not_iso_delta_actionQuotient_printed_rhs` (in
  `Papers/arxiv_2407_21129/DifferencesOfPowers.lean`) shows that for the trivial group $G = 1$, a
  two-element set $A$, and $X = \emptyset$, $\Delta[X^A / G](\emptyset)$ has cardinality $1$ while
  $\sum_{B \in S} A^B / \mathrm{Stab}(B)$ has cardinality $5$.
- **Repair**:
  `Papers.arxiv_2407_21129.deltaActionQuotientTransversalIso` and
  `Papers.arxiv_2407_21129.deltaActionQuotientIso` establish the natural isomorphism
  $\Delta[X^A / G] \cong \sum_{B \in S} X^B / \mathrm{Stab}(B)$, from which the closure of
  generalized and extended divided power series under $\Delta$ (formalized as
  `Papers.arxiv_2407_21129.generalizedDividedPowerFunctor_delta_closed` and
  `Papers.arxiv_2407_21129.extendedDividedPowerFunctor_delta_closed`) follows.

---

### 3. Omission of $\kappa_1 = 0$ in the proper-subset orbit decomposition (`Section4.tex:522, 544`)

- **Source statement (`Section4.tex`, lines 522 and 544, `arXiv:2407.21129v1`)**:
  The isomorphism-class parametrization for the proper-subset groupoid $\mathbb{P}(A)$
  (`Section4.tex`, lines 514–522) and the resulting Corollary (`Section4.tex`, lines 536–546)
  state that
  $$\Delta(X^A \otimes_{S_A} C) = \sum_\kappa X^{A_\kappa} \otimes_{S_{A_\kappa} \times S_{A'_\kappa}} C$$
  where $\kappa = (\kappa_1, \kappa_2)$ runs over pairs of cardinals satisfying
  $\kappa_1, \kappa_2 > 0$ and $\kappa_1 + \kappa_2 = \#A$.
- **Explanation**:
  While $A_\kappa \subsetneq A$ forces $\kappa_2 = \#(A \setminus A_\kappa) > 0$, whenever $A$ is
  nonempty the empty subset $\emptyset \subsetneq A$ is a proper subset with $\kappa_1 = 0$ and
  $\kappa_2 = \#A$. It contributes the constant summand
  $X^\emptyset \otimes_{S_\emptyset \times S_A} C \cong C / S_A$, matching the $k = 0$ term in
  Proposition 4.4 (`Section4.tex`, line 239) for finite $n \ge 1$.
- **Counterexample**:
  `Papers.arxiv_2407_21129.exists_orbitProperSubset_cardinal_zero_fst` and
  `Papers.arxiv_2407_21129.not_iso_deltaSymmetricTensor_pos_fst` (in
  `Papers/arxiv_2407_21129/DifferencesOfAnalytic.lean`) show that when $A = C = 1$, every proper
  subset orbit has $\kappa_1 = 0$, so restricting the coproduct to $\kappa_1 > 0$ produces the
  empty functor at $X = \emptyset$, whereas $\Delta[X^1 \otimes_{S_1} 1](\emptyset)$ is nonempty.
- **Repair**:
  `Papers.arxiv_2407_21129.orbitProperSubset_cardinal_pos_compl`,
  `Papers.arxiv_2407_21129.deltaSymmetricTensorIsoCoprodProdGroup`, and
  `Papers.arxiv_2407_21129.deltaSymmetricTensorIsoCoprodQuot` establish the decomposition indexed
  over all proper-subset orbits `OrbitProperSubset (Equiv.Perm A) A` (with $\kappa_1 \ge 0$ and
  $\kappa_2 > 0$), from which closure of generalized analytic functors under $\Delta$
  (`Papers.arxiv_2407_21129.generalizedAnalyticFunctor_delta_closed`) follows.

---

### 4. Overcounting in the explicit softening formula for $(\mathrm{Lan}_I F)(n)$ (`Section5.tex:391–406`)

- **Source statement (`Section5.tex`, lines 391–406, `arXiv:2407.21129v1`)**:
  The displayed remark for the left Kan extension of a species $F \colon \mathbf{Bij} \to \mathbf{Set}$
  along $I \colon \mathbf{Bij} \hookrightarrow \mathbf{Surj}$ writes
  $$(\mathrm{Lan}_I F)(n) = \sum_{f \colon m \twoheadrightarrow n} F(m)/_\sim,$$
  stating that the sum runs over all surjections $f \colon m \twoheadrightarrow n$ and $\sim$
  quotients $F(m)$ by the stabilizer $\{\sigma \in S_m \mid f \circ \sigma = f\}$.
- **Explanation**:
  By the coend formula for left Kan extensions,
  $(\mathrm{Lan}_I F)(n) \cong \sum_{m \ge 0} (\mathbf{Surj}(m, n) \times F(m)) / S_m$.
  Decomposing $\mathbf{Surj}(m, n)$ into $S_m$-orbits yields a sum over a transversal of
  $S_m$-orbits of surjections $f \colon m \twoheadrightarrow n$, with summand
  $F(m) / \mathrm{Stab}_{S_m}(f)$. Summing over all surjections $f$ rather than $S_m$-orbits
  overcounts each orbit by $|S_m| / |\mathrm{Stab}_{S_m}(f)|$.
- **Counterexample**:
  `Papers.arxiv_2407_21129.not_nonempty_equiv_softenSpecies_printed` (in
  `Papers/arxiv_2407_21129/SoftAnalyticFunctors.lean`) takes the species $F$ concentrated in
  arity $2$ with $F(2) = 1$ (trivial $S_2$-action) and evaluates at $n = 2$: the true Kan extension
  $(\mathrm{Lan}_I F)(2)$ is a singleton, whereas the printed sum `softenPrintedObj F (mk 2)`
  contains two distinct elements corresponding to the two bijections $2 \twoheadrightarrow 2$.
- **Repair**:
  `Papers.arxiv_2407_21129.softenSpeciesIsoQuot` and
  `Papers.arxiv_2407_21129.softenSpeciesObjEquiv` establish the joint-quotient presentation
  $(\mathrm{Lan}_I F)(n) \simeq \left(\sum_{f \colon m \twoheadrightarrow n} F(m)\right) / S_m$,
  and `Papers.arxiv_2407_21129.softenSpeciesObjEquivOrbitQuot` proves the orbit-transversal
  decomposition $(\mathrm{Lan}_I F)(n) \simeq \sum_{m} \sum_{[f] \in \mathbf{Surj}(m, n)/S_m} F(m)/\mathrm{Stab}_{S_m}(f)$.

## Source & Attribution

- **Title**: *Taut functors and the difference operator*
- **Author(s)**: Robert Paré
- **Copyright**: Copyright © 2024 Robert Paré (`\copyrightyear{2024}`)
- **Source**: https://arxiv.org/abs/2407.21129 (`arXiv:2407.21129v1`); published in *Theory and Applications of Categories* (2025), DOI: https://doi.org/10.70930/tac/6c9naj3e
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
