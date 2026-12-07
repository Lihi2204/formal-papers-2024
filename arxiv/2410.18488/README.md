# Kac's Lemma and Countable Generators for Actions of Countable Groups (`arXiv:2410.18488v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing Tom Meyerovitch and Benjamin Weiss, *Kac's Lemma and countable generators for actions of countable groups* (`arXiv:2410.18488v2`, compiled source `main.tex`, lines 1–708), together with Lean counterexamples and amended formulations proved under standard Lean axioms.

---

### 1. Inverse Action in the Shape Pushforward Sum (Section 2, Lemma 2.1 / Equation (12))

- **Source location**: `main.tex`, Section 2, Lemma 2.1, Equation (12), lines 306–358.
- **Note**: For a measurable function $\phi : A \to \mathbb{N}$ whose sets $T_\gamma^{-1}(\phi^{-1}(\{n\}))$ ($n \in \mathbb{N}$, $\gamma \in B_n$) are pairwise disjoint, Equation (12) defines
  $$f_\phi(x) = \sum_{\gamma \in B_{\phi(x)}} f(T_\gamma(x)).$$
  However, because $T_\gamma$ is $\mu$-preserving, the change of variables on $T_\gamma^{-1}(\phi^{-1}(\{n\}))$ satisfies
  $$\int_{T_\gamma^{-1}(\phi^{-1}(\{n\}))} f(x)\,d\mu(x) = \int_{\phi^{-1}(\{n\})} f(T_\gamma^{-1}(x))\,d\mu(x),$$
  so the pushforward sum should evaluate $f$ at $T_\gamma^{-1}(x)$ rather than $T_\gamma(x)$ (matching the fiber sum $f_\kappa(x) = \sum_{y : T_\kappa(y) = x} f(y)$ in Proposition 1.3, where $T_\gamma(y) = x$ implies $y = T_\gamma^{-1}(x)$).
- **Lean counterexample**: `Papers.arxiv_2410_18488.lemma_2_1_uninverted_counterexample` in `Papers/arxiv_2410_18488/Allocation.lean` constructs a probability-preserving action of a finite permutation group on `Fin 3`, a measurable set $A = \{0, 1\}$, a two-valued shape map $\phi$ ($\phi(0) = 0$, $\phi(1) = 1$), and a nonnegative function $f$ satisfying the disjointness and full-measure partition hypotheses of Lemma 2.1 for which $\int_A \sum_{\gamma \in B_{\phi(x)}} f(\gamma \cdot x)\,d\mu(x) > \int_X f\,d\mu(x)$, violating both the upper bound and equality.
- **Amended declarations**: `Papers.arxiv_2410_18488.shapePushSum`, `lintegral_shapePushSum_le`, `lintegral_shapePushSum_eq`, `setLIntegral_shapePushSum_le`, and `setLIntegral_shapePushSum_eq` in `Papers/arxiv_2410_18488/Allocation.lean` define $f_\phi(x) = \sum_{\gamma \in B_{\phi(x)}} f(\gamma^{-1} \cdot x)$ and establish both the general upper bound and full-measure equality.

---

### 2. Level-Set Disjointness for Finite Groups and Canonical Index Selection in Lemma 2.3 (Section 2, Lemma 2.3 / Equations (14)–(15))

- **Source location**: `main.tex`, Section 2, Lemma 2.3, Equations (14)–(15), lines 386–407.
- **Note**:
  1. Lemma 2.3 asks for a single sequence of finite subsets $B_1, B_2, \ldots \subset \Gamma$ such that for every probability-preserving $\Gamma$-action, sweep-out set $A$, and $A$-allocation $\kappa$, the level sets $\{x \in A : B_\kappa(x) = B_n\}$ form a disjoint partition $A = \biguplus_{n=1}^\infty \{x \in A : B_\kappa(x) = B_n\} \pmod\mu$. When $\Gamma$ is finite and non-trivial, $\Gamma$ has only finitely many subsets, so any infinite sequence $(B_n)_{n \ge 1}$ must repeat subsets and cannot make all level sets $\{x \in A : B_\kappa(x) = B_n\}$ pairwise disjoint simultaneously for every allocation.
  2. In Equation (15), the definition $\phi(x) = n$ if $B_\kappa(x) = B_n$ ($x \in A$) is ambiguous when subsets repeat in the sequence $(B_n)_{n \ge 1}$ (which is unavoidable when $\Gamma$ is finite) and requires a canonical index selection such as the least $n$ with $B_\kappa(x) = B_n$.
- **Lean counterexample**: `Papers.arxiv_2410_18488.lemma_2_3_finite_group_counterexample` in `Papers/arxiv_2410_18488/Allocation.lean` proves for the finite non-trivial group `Equiv.Perm Bool` acting on `Bool` with normalized counting measure that for any sequence $(B_n)_{n \in \mathbb{N}}$ of subsets of `Equiv.Perm Bool`, there exists an $A$-allocation $\kappa$ (for $A = \mathrm{univ}$) whose level sets $\{x \in A : B_\kappa(x) = B_n\}$ are not pairwise disjoint.
- **Amended declarations**:
  - `Papers.arxiv_2410_18488.exists_finset_seq_allocation_partition_of_infinite` (`Papers/arxiv_2410_18488/Allocation.lean`) proves the exact pairwise-disjoint level-set partition for every infinite countable group $\Gamma$ (enumerating the countably infinite collection of finite subsets of $\Gamma$ without repetition).
  - `Papers.arxiv_2410_18488.exists_finset_seq_allocation_kac_partition` (`Papers/arxiv_2410_18488/Allocation.lean`) holds for every countable group $\Gamma$ (finite or infinite) by assigning to each $x \in A$ the least index $n = \min\{m : B_\kappa(x) = B_m\}$, yielding a measurable Kac function $\phi : A \to \mathbb{N}$ satisfying both the disjoint orbit partition and $\int_A |B_{\phi(x)}|\,d\mu(x) = 1$.

---

### 3. Almost-Everywhere vs. Pointwise Class Preservation in Theorem 1.8 (Section 1 & Section 4, Theorem 1.8 / Equations (9)–(11))

- **Source location**: `main.tex`, Section 1, Theorem 1.8, Equations (9)–(11), lines 266–282, and Section 4, lines 537–561.
- **Note**: Theorem 1.8 assumes that $\tau : X \to X$ is $\mathcal{B}$-measurable and satisfies $(x, \tau(x)) \in \mathcal{R}$ $\mu$-almost everywhere, while defining
  $$f_\tau(x) = \sum_{y \in \tau^{-1}(\{x\})} f(y)$$
  and concluding $\int_X f(x)\,d\mu(x) = \int_X f_\tau(x)\,d\mu(x)$ and $\int_X |\tau^{-1}(\{x\})|\,d\mu(x) = 1$ over all set-theoretic preimages $y \in \tau^{-1}(\{x\})$ in $X$. In Section 4, the proof defines $m(x) = \min\{n \in \mathbb{N} : T_{\gamma_n}(x) = \tau(x)\}$ for every $x \in X$, which requires $(x, \tau(x)) \in \mathcal{R}$ everywhere. On an uncountable standard probability space, a Borel $\mu$-null set $C \subset X$ can be mapped surjectively onto $X$ across inequivalent $\mathcal{R}$-classes without altering the $\mu$-a.e. hypothesis $(x, \tau(x)) \in \mathcal{R}$, adding an extraneous preimage to every fiber $\tau^{-1}(\{x\})$.
- **Lean counterexample**: `Papers.arxiv_2410_18488.kac_orbit_relation_ae_counterexample` in `Papers/arxiv_2410_18488/EquivalenceRelation.lean` instantiates the ergodic measure-preserving dyadic tail relation `TauCeti.eZero` on Cantor space $(\mathbb{N} \to \mathrm{Bool}, \mu_{\mathrm{coin}})$ with the Borel null set $C = \{x : \forall n,\, x(2n) = \mathrm{false}\}$ and the measurable map $\tau(x) = (n \mapsto x(2n+1))$ for $x \in C$ and $\tau(x) = x$ for $x \notin C$. Here $(x, \tau(x)) \in E_0$ holds $\mu_{\mathrm{coin}}$-almost everywhere, yet $|\tau^{-1}(\{z\})| = 2$ for every $z \notin C$, so $\int_X |\tau^{-1}(\{z\})|\,d\mu_{\mathrm{coin}}(z) = 2 \ne 1$ and $\int_X \mathbf{1}_C\,d\mu_{\mathrm{coin}} = 0 \ne 1 = \int_X (\mathbf{1}_C)_\tau\,d\mu_{\mathrm{coin}}$.
- **Amended declarations**:
  - Under the pointwise hypothesis $\forall x,\, E\,x\,(\tau(x))$: `Papers.arxiv_2410_18488.lintegral_fiberPushSum_eq` and `lintegral_preimage_encard_eq_one` (`Papers/arxiv_2410_18488/EquivalenceRelation.lean`).
  - Under the $\mu$-almost-everywhere hypothesis $\forallᵐ x \partial\mu,\, E\,x\,(\tau(x))$: `Papers.arxiv_2410_18488.lintegral_relFiberPushSum_eq_of_ae` and `lintegral_relPreimage_encard_eq_one_of_ae` (summing over relation-compatible preimages $\{y \in \tau^{-1}(\{x\}) : E\,y\,x\}$), as well as `exists_ae_eq_lintegral_preimage_encard_eq_one_of_ae` (modifying $\tau$ on the null set where $\neg E\,x\,(\tau(x))$).

---

### 4. Finite Generation Hypothesis for Necessity in Corollary 5.4 (Section 5, Unlabeled Corollary)

- **Source location**: `main.tex`, Section 5, unlabeled final corollary (lines 672–698).
- **Note**: Corollary 5.4 asserts that a probability-preserving action of a countable group $\Gamma$ on a standard probability space admits a countable generator if and only if the finite-orbit locus $X_0 = \{x \in X : |\Gamma \cdot x| < \infty\}$ is essentially countable (and deduces that every ergodic action of a countable group admits a countable generator). Both the sufficiency direction (essential countability of $X_0$ implies existence of a countable generator) and the ergodic theorem hold unconditionally for every countable group $\Gamma$. However, the necessity proof (lines 676–681) writes $X_0 = \bigcup_{F \Subset \Gamma} X_F$ with $X_F = \{x \in X : \{T_\gamma(x)\}_{\gamma \in \Gamma} = \{T_\gamma(x)\}_{\gamma \in F}\}$ and assumes that a countable generator $\mathcal{P}$ must separate points of $X_F$ via iterates along the fixed finite set $F$. When $\Gamma$ is infinitely generated, the group elements realizing the orbit of $x \in X_F$ can vary measurably with $x$ across infinitely many generators, allowing a finite partition to separate uncountably many $2$-point orbits.
- **Lean counterexample**: `Papers.arxiv_2410_18488.countableGenerator_not_isEssentiallyCountable_counterexample` in `Papers/arxiv_2410_18488/CountableGenerator.lean` constructs the probability-preserving action of the infinitely generated countable Boolean group $\Gamma = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ on the atomless Cantor product space $(\{0,1\}^{\mathbb{N}} \times \{0,1\}, \mu_{\mathrm{coin}} \otimes \mu_{\mathrm{bit}})$ given by $f \cdot (y, b) = (y, b \oplus \sum_{n : y_n = 1} f(n))$. Every orbit has cardinality at most $2$ ($X_0 = X$ has measure $1$ and is atomless, hence not essentially countable), while the $2$-element clopen partition $\{Y \times \{0\}, Y \times \{1\}\}$ generates the entire Borel $\sigma$-algebra.
- **Amended declarations**:
  - `Papers.arxiv_2410_18488.exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet` and `Papers.arxiv_2410_18488.exists_isCountableGenerator_of_ergodicSMul` in `Papers/arxiv_2410_18488/CountableGenerator.lean` establish unconditional sufficiency and the ergodic countable generator theorem for arbitrary countable groups $\Gamma$.
  - `Papers.arxiv_2410_18488.exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg` in `Papers/arxiv_2410_18488/CountableGenerator.lean` establishes the exact equivalence under `[Group.FG Γ]`.

## Source & Attribution

- **Title**: *Kac's Lemma and countable generators for actions of countable groups*
- **Author(s)**: Tom Meyerovitch, Benjamin Weiss
- **Copyright**: Copyright © 2025 Tom Meyerovitch, Benjamin Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18488 (`arXiv:2410.18488v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Formalization Scope

This directory contains a complete Lean 4 formalization of the compiled text of Tom Meyerovitch and Benjamin Weiss, *Kac's Lemma and countable generators for actions of countable groups* (`arXiv:2410.18488v2`, `main.tex` lines 1–708 up to `\end{document}`), exported through `Papers/arxiv_2410_18488.lean`.

- **Axiom footprint**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `sorry`.
- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and special cases in Sections 1–5 of `main.tex` are formalized on canonical Mathlib and TauCeti measure-theoretic, group-action, and standard Borel carriers, together with concrete benchmark instantiations (finite cyclic rotations on `Fin 3`, planar non-almost-convex lattice triangles, the dyadic tail relation $E_0$, an infinitely generated Boolean-group counterexample, and the infinite Bernoulli shift over $\mathbb{Z}$).
- **Statement discrepancies**: Four subtle edge-case hypotheses in the preprint (`Lemma 2.1`, `Lemma 2.3`, `Theorem 1.8`, and `Corollary 5.4`) are documented in `## Formalization Notes` with Lean counterexamples and sharp amended theorems.

## Module Map

| Source section (`main.tex` lines) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 (`80–124`, `170–181`) | `Papers/arxiv_2410_18488/ClassicalKac.lean` | Classical Kac's lemma (`Theorem 1.1`), Poincaré recurrence finiteness of $r_A$, conditional expectation identities, and invariance of the first return map $T_A$ |
| Section 1 (`128–168`, `206–234`) & Section 2 (`302–440`) | `Papers/arxiv_2410_18488/Allocation.lean` | $A$-allocations (`Definition 1.2`), cells $B_\kappa(x)$, fiber pushforward formula (`Proposition 1.3`), sweep-out sets (`Definition 1.4`), universal finite-shape Kac sequences (`Theorem 1.5`), and `Lemmas 2.1–2.3` |
| Section 1 (`170–181`, `235–251`) & Section 3 (`441–528`) | `Papers/arxiv_2410_18488/AlmostConvex.lean` | Almost convex subsets of $\mathbb{Z}^d$ (`Definition 1.6`), norm-monotone first-hit allocations and Voronoi cell sandwich (`Proposition 1.7`), $d = 1$ interval characterization, and $\mathbb{Z}$-action recovery of Kac's lemma |
| Section 1 (`252–299`) & Section 4 (`532–561`) | `Papers/arxiv_2410_18488/EquivalenceRelation.lean` | Feldman–Moore realization and Kac's lemma for probability-preserving countable Borel equivalence relations (`Theorem 1.8`), finite uniform case, injective full-group case, and backward-hit map |
| Section 5 (`563–628`) | `Papers/arxiv_2410_18488/SweepOutPartition.lean` | Countable measurable partitions, orbit-generated $\sigma$-algebras, countable generators (`Definition 5.2`), finite-orbit locus $X_0$, essential countability, and sweep-out partitions (`Lemma 5.1`) |
| Section 5 (`630–703`) | `Papers/arxiv_2410_18488/CountableGenerator.lean` | Countable generator theorem for actions with a.s. infinite orbits (`Theorem 5.3`), unconditional sufficiency and ergodic generator theorem, finitely generated equivalence (`Corollary 5.4`), counterexample, and Bernoulli shift instantiation |
| Umbrella (`1–708`) | `Papers/arxiv_2410_18488.lean` | Re-exports all six modules under `Papers.arxiv_2410_18488` |

## Key Definitions and Theorems

- **Classical Kac's Lemma & First Return Map (`ClassicalKac.lean`)**:
  - `firstReturnTime`, `firstReturnTimeNat`, `firstReturnMap`: $\mathbb{N}_\infty$- and $\mathbb{N}$-valued first return times $r_A(x)$ and induced return transformation $T_A(x) = T^{r_A(x)}(x)$.
  - `setLIntegral_firstReturnTime_eq_one`, `integrableOn_firstReturnTimeNat`, `setIntegral_firstReturnTimeNat_eq_one`, `integral_cond_firstReturnTimeNat`: classical Kac's lemma $\int_A r_A(x)\,d\mu(x) = 1$ and $\mathbb{E}[r_A \mid A] = 1/\mu(A)$.
  - `measurePreserving_firstReturnMap_restrict`, `measurePreserving_firstReturnMap_cond`: measure preservation of $T_A$ on $\mu\rvert_A$ and $\mu[\cdot \mid A]$.
- **Allocations & Generalized Kac's Lemma (`Allocation.lean`)**:
  - `IsAllocation`, `allocationCell`, `allocationMap`, `allocationFiberEquiv`, `allocationPushSum`: $A$-allocations $\kappa : X \to \Gamma$, cells $B_\kappa(x) = \{\gamma \in \Gamma : \kappa(\gamma^{-1} \cdot x) = \gamma\}$, canonical bijection $\{y : T_\kappa(y) = x\} \simeq B_\kappa(x)$, and fiber pushforward $f_\kappa(x)$.
  - `setLIntegral_allocationPushSum_eq`, `setLIntegral_allocationCell_encard_eq_one`, `setIntegral_allocationCell_ncard_eq_one`: Kac's formula $\int_A f_\kappa\,d\mu = \int_X f\,d\mu$ and expected cell size $\int_A |B_\kappa(x)|\,d\mu(x) = 1$.
  - `IsSweepOutSet`, `ergodicSMul_iff_forall_isSweepOutSet`, `firstHitAllocation`, `exists_kac_shape_seq_group_action`: sweep-out sets, ergodicity characterization, and universal finite-shape sequences $(B_n)_{n \in \mathbb{N}}$ with $1 \in B_n$ for arbitrary countable groups.
- **Almost Convex $\mathbb{Z}^d$-Shapes (`AlmostConvex.lean`)**:
  - `intLatticeToEuclidean`, `IsAlmostConvex`, `normMonotoneIntLatticeEquiv`, `strictVoronoiCell`, `weakVoronoiCell`: Euclidean embedding of $\mathbb{Z}^d$, almost convexity, and the perturbed Voronoi sandwich $B^<(x) \subseteq B_\kappa(x) \subseteq B^{\le}(x)$.
  - `exists_almostConvex_kac_shape_seq_intLattice`: universal sequences of finite almost convex subsets of $\mathbb{Z}^d$ containing $0$ for probability-preserving $\mathbb{Z}^d$-actions.
- **Countable Borel Equivalence Relations (`EquivalenceRelation.lean`)**:
  - `exists_measurePreserving_freeGroup_action_of_isCountableBorel`, `fiberPushSum`, `relFiberPushSum`: Feldman–Moore realization of $\mu$-preserving countable Borel equivalence relations and fiber pushforwards.
  - `lintegral_fiberPushSum_eq`, `lintegral_preimage_encard_eq_one`, `lintegral_relFiberPushSum_eq_of_ae`, `exists_ae_eq_lintegral_preimage_encard_eq_one_of_ae`: Kac's formula $\int_X f_\tau\,d\mu = \int_X f\,d\mu$ and $\int_X |\tau^{-1}(\{x\})|\,d\mu(x) = 1$, plus `measurePreserving_of_injective_ae_rel` and the backward-hit derivation `setLIntegral_firstReturnTime_eq_one_via_orbitRel`.
- **Sweep-Out Partitions & Countable Generators (`SweepOutPartition.lean`, `CountableGenerator.lean`)**:
  - `IsCountableMeasurablePartition`, `orbitGeneratedSigma`, `IsCountableGenerator`, `finiteOrbitSet`, `IsEssentiallyCountable`: countable measurable partitions, $\Gamma$-invariant generated $\sigma$-algebras modulo $\mu$-null sets, and essential countability of the finite-orbit locus $X_0$.
  - `exists_countable_sweepOut_partition`: countable measurable partitions into sweep-out sets of measure at most $\varepsilon$ when $\mu$-almost every orbit is infinite.
  - `exists_isCountableGenerator_of_ae_infinite_orbit`, `exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet`, `exists_isCountableGenerator_of_ergodicSMul`, `exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg`: existence of countable generators for actions with a.s. infinite orbits, unconditional sufficiency, the ergodic countable generator theorem, and exact equivalence for finitely generated groups.
