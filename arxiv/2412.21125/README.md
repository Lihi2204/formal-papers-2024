# Optimal E-Value Testing for Properly Constrained Hypotheses (`arXiv:2412.21125v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Eugenio Clerico, *Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v3`), inside `namespace Papers.arxiv_2412_21125`.

## Formalization Notes

The notes below record minor mathematical discrepancies identified between the compiled LaTeX source `main.tex` (`arXiv:2412.21125v3`, by Eugenio Clerico) and the sharp statements verified in Lean 4 inside `Papers.arxiv_2412_21125`. Each item includes a concrete counterexample formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the corresponding adjusted formulation, and verification that all downstream results in the paper remain unaffected.

---

### 1. `lemma:convP` (`main.tex:825–832`, `arXiv:2412.21125v3`): Topological support inclusion for discontinuous Borel constraints

#### Source statement

Lemma 23 (`lemma:convP`, `main.tex:825–827`) assumes a closed set $\mathcal{X} \subseteq \mathbb{R}^n$ and a Borel function $\Phi : \mathcal{X} \to \mathbb{R}^m$ with $\mathcal{C} = \operatorname{conv} \Phi(\mathcal{X})$ and relative boundary $\partial \mathcal{C}$. After proving $0 \in \mathcal{C}$ whenever there exists $P \in \mathcal{P}_\Phi$ with $\langle P, \Phi \rangle = 0$, the second sentence asserts that if $0 \in \partial\mathcal{C}$ and $\langle P, \Phi \rangle = 0$, then
$$\operatorname{Supp} P \subseteq \Phi^{-1}\!\left(\bigcap_{\pi \in \Pi_0} \pi\right) \subseteq \Phi^{-1}(\partial\mathcal{C}),$$
where $\Pi_0$ is the set of supporting hyperplanes of $\mathcal{C}$ containing $0$.

#### Discrepancy and counterexample

For a general discontinuous Borel function $\Phi$, a supporting hyperplane preimage $\Phi^{-1}(\pi)$ need not be closed in $\mathcal{X}$. Consequently, $P$-null subsets of $\mathcal{X}$ that lie inside the topological support $\operatorname{Supp} P$ may map outside $\bigcap_{\pi \in \Pi_0} \pi$ and even into $\operatorname{rel\,int} \mathcal{C}$.

In Lean (`Papers/arxiv-2412.21125/ConvexGeometry.lean`), `Papers.arxiv_2412_21125.lemma_convP_borel_counterexample` constructs $\mathcal{X} = [0, 1] \subseteq \mathbb{R}^1$, the Borel map
$$\Phi(x) = \begin{cases} 1/2 & \text{if } x = 1/2, \\ 1 & \text{if } x = 1, \\ 0 & \text{otherwise}, \end{cases}$$
and $P = \mathrm{Uniform}([0, 1])$. Then $0 \in \partial\mathcal{C}$ (with $\mathcal{C} = [0, 1]$), $P \in \mathcal{P}_\Phi$, and $\langle P, \Phi \rangle = 0$, yet $1/2 \in \operatorname{Supp} P$ while $\Phi(1/2) = 1/2 \in \operatorname{rel\,int} \mathcal{C}$.

#### Repair and downstream effect

1. **Borel almost-everywhere form**: `Papers.arxiv_2412_21125.lemma_convP_ae` proves that for arbitrary Borel measurable $\Phi$, $\Phi(x) \in \bigcap_{\pi \in \Pi_0} \pi$ and $\Phi(x) \in \partial\mathcal{C}$ hold $P$-almost everywhere.
2. **Continuous topological-support form**: `Papers.arxiv_2412_21125.lemma_convP` proves the literal topological-support inclusion $\operatorname{Supp} P \subseteq \Phi^{-1}(\bigcap_{\pi \in \Pi_0} \pi) \subseteq \Phi^{-1}(\partial\mathcal{C})$ under continuity of $\Phi$.
3. Every downstream use of `lemma:convP` in Sections 4–10 (`lemma:finicovpro`, `lemma:profull`, `lemma:Hsfic`, `mean_mem_convexHull`) applies to continuous constraints $\Phi$, so all downstream results hold unmodified.

---

### 2. `lemma:gru` (`main.tex:865–868`, `arXiv:2412.21125v3`): Non-uniqueness of the KL minimiser when $\operatorname{Supp} Q \subsetneq \mathcal{X}$

#### Source statement

Lemma 27 (`lemma:gru`, `main.tex:865–870`) assumes a properly loosely constrained hypothesis $\mathcal{H}$ on a finite set $\mathcal{X}$ and an arbitrary $Q \in \mathcal{P}_{\mathcal{X}}$, and states that there exists a *unique* minimiser $P_Q \in \mathcal{H}$ of $P \mapsto \mathrm{KL}(Q \mid P)$, whose support contains $\operatorname{Supp} Q$, before defining $E_Q(x) = Q(\{x\})/P_Q(\{x\})$ on $\operatorname{Supp} Q$ (and $0$ elsewhere) and proving its log-utility optimality and uniqueness on $\operatorname{Supp} Q$.

#### Discrepancy and counterexample

Since $\mathrm{KL}(Q \mid P) = \sum_{x \in \operatorname{Supp} Q} Q(\{x\}) \log(Q(\{x\})/P(\{x\}))$ depends only on the masses $\{P(\{x\}) : x \in \operatorname{Supp} Q\}$ whenever $\operatorname{Supp} Q \subseteq \operatorname{Supp} P$, strict convexity of $P \mapsto \mathrm{KL}(Q \mid P)$ pins down $P_Q(\{x\})$ uniquely on $\operatorname{Supp} Q$, but does not pin down $P_Q$ on $\mathcal{X} \setminus \operatorname{Supp} Q$ when $\operatorname{Supp} Q \subsetneq \mathcal{X}$.

In Lean (`Papers/arxiv-2412.21125/InformationProjection.lean`), `Papers.arxiv_2412_21125.lemma_gru_minimizer_nonunique_counterexample` constructs $\mathcal{X} = \{-1, 0, 1\} \subseteq \mathbb{R}^1$ with tight constraint $\Phi'(x) = 2x^2 - 1$ and slack constraint $\Phi''(x) = x$, and sets $Q = \delta_0$ (so $\operatorname{Supp} Q = \{0\} \subsetneq \mathcal{X}$). Every $P \in \mathcal{H}$ satisfies $P(\{0\}) = 1/2$ and $\mathrm{KL}(Q \mid P) = \log 2$, so the distinct fully supported measures
$$P_1 = \tfrac{1}{4}\delta_{-1} + \tfrac{1}{2}\delta_0 + \tfrac{1}{4}\delta_1, \qquad P_2 = \tfrac{1}{8}\delta_{-1} + \tfrac{1}{2}\delta_0 + \tfrac{3}{8}\delta_1$$
both belong to $\mathcal{H}$ and globally minimise $P \mapsto \mathrm{KL}(Q \mid P)$.

#### Repair and downstream effect

1. **General $Q \in \mathcal{P}_{\mathcal{X}}$**: `Papers.arxiv_2412_21125.lemma_gru` proves existence of a KL-minimiser $P_Q \in \mathcal{H}$, $\operatorname{Supp} Q \subseteq \operatorname{Supp} P_Q$, uniqueness of $P_Q(\{x\})$ for every $x \in \operatorname{Supp} Q$ (hence uniqueness of $E_Q$ everywhere on $\mathcal{X}$), e-variable validity and log-utility optimality of $E_Q$, and coincidence on $\operatorname{Supp} Q$ of any e-variable $E$ satisfying $E(x) = Q(\{x\})/P(\{x\})$ on $\operatorname{Supp} Q$.
2. **Full-support case**: `Papers.arxiv_2412_21125.lemma_gru_unique_of_fullSupport` establishes global uniqueness of $P_Q \in \mathcal{H}$ under the additional assumption $\operatorname{Supp} Q = \mathcal{X}$.
3. Downstream `lemma:loosefin` uses only existence of a KL-minimiser and uniqueness of $E_Q$ on $\operatorname{Supp} Q$, so the Appendix C proof goes through without loss.

---

### 3. `prop:loosely` (`main.tex:568–571, 887, 889`, `arXiv:2412.21125v3`): Pair-level properness condition and non-compactness of non-minimal dual parameter sets

#### Source statements

Proposition 6 (`prop:loosely`, `main.tex:568–571`) asks for a "properly loosely constrained hypothesis $\mathcal{H}$ on $\mathcal{X}$, with $\Phi': \mathcal{X} \to \mathbb{R}^{m'}$ and $\Phi'': \mathcal{X} \to \mathbb{R}^{m''}$ tight and slack constraints", and claims that $\tilde{\mathcal{E}}_{\mathcal{H}}^\vee$ is the optimal e-class for $\mathcal{H}$. In Appendix C (`main.tex:887, 889`), the proof asserts that (i) $0 \in \operatorname{rel\,int}(\operatorname{conv} \Phi(\mathcal{X}))$ for $\Phi = (\Phi', \Phi'')$, and (ii) the restricted dual parameter sets $\tilde{\Lambda}_{\Phi', \Phi'' \mid S}$ are compact as closed subsets of $\Lambda_{\Phi \mid S}$ (citing `lemma:mincomp`).

#### Discrepancies and counterexamples

Two distinct points arise when translating these steps verbatim:

1. **Pair-level properness (`main.tex:568–571, 887`)**: By Definition 10 (`def:loosely`, `main.tex:562–565`), $\mathcal{H}$ is properly loosely constrained if there exists *some* pair $(\Psi', \Psi'')$ describing $\mathcal{H}$ with $0 \in \operatorname{rel\,int}(\operatorname{conv} (\Psi', \Psi'')(\mathcal{X}))$. An arbitrary pair $(\Phi', \Phi'')$ realizing the same $\mathcal{H}$ need not satisfy $0 \in \operatorname{rel\,int}(\operatorname{conv} (\Phi', \Phi'')(\mathcal{X}))$, in which case $\tilde{\mathcal{E}}_{\mathcal{H}}^\vee$ can fail to be optimal.
   - `Papers.arxiv_2412_21125.prop_loosely_nonproper_counterexample` (`Papers/arxiv-2412.21125/LooseCounterexamples.lean`) constructs $\mathcal{X} = \{-1, 0, 1\} \subseteq \mathbb{R}^1$ with $\Phi'(x) = x$ and $\Phi''(x) = x^2$. The hypothesis $\mathcal{H} = \{P \in \mathcal{P}_{\mathcal{X}} : \langle P, X \rangle = 0\}$ is properly loosely constrained (witnessed by $(\Phi', 0)$), and $(\Phi', \Phi'')$ is a loose constraint pair for $\mathcal{H}$, yet $0 \notin \operatorname{rel\,int}(\operatorname{conv}(\Phi', \Phi'')(\mathcal{X}))$ and $\tilde{\mathcal{E}}_{\Phi',\Phi''}^\vee$ is not optimal (for instance, $1 - x^2 \in \tilde{\mathcal{E}}_{\Phi',\Phi''}^\vee$ is strictly dominated by the constant $1$).
2. **Unbounded dual parameters for non-minimal $\Phi = (\Phi', \Phi'')$ (`main.tex:889`)**: Even when $0 \in \operatorname{rel\,int}(\operatorname{conv}\Phi(\mathcal{X}))$ holds, $\Phi = (\Phi', \Phi'')$ can still fail to be minimal (because tight constraints can be linearly dependent, or $0 \notin \operatorname{int}(\operatorname{conv}\Phi(\mathcal{X}))$). By `lemma:mincomp`, $\Lambda_{\Phi \mid S}$ and $\tilde{\Lambda}_{\Phi', \Phi'' \mid S}$ can then remain unbounded and non-compact even on a finite matching set $S = \mathcal{X}$.
   - `Papers.arxiv_2412_21125.looseLambda_unbounded_of_isProperLooseConstraintPair` (`Papers/arxiv-2412.21125/LooseCounterexamples.lean`) constructs $\mathcal{X} = \{-1, 0, 1\} \subseteq \mathbb{R}^1$ with $\Phi'(x) = (x, x)$ and $\Phi''(x) = x^2 - 1/2$: here $\mathcal{X}$ is a finite matching set and $(\Phi', \Phi'')$ satisfies $0 \in \operatorname{rel\,int}(\operatorname{conv}(\Phi', \Phi'')(\mathcal{X}))$, yet $0 \notin \operatorname{int}(\operatorname{conv}(\Phi', \Phi'')(\mathcal{X}))$ and both $\tilde{\Lambda}_{\Phi',\Phi''}$ and $\Lambda_{\Phi \mid \mathcal{X}}$ are unbounded and non-compact.

#### Repairs and downstream effect

1. `Papers.arxiv_2412_21125.prop_loosely` (along with `lemma_loosefin` and `prop_comp_loosely`) explicitly requires `IsProperLooseConstraintPair X H Φ' Φ''`, matching the intended pair-level hypothesis of `def:loosely`. `Papers.arxiv_2412_21125.exists_optimalEClass_of_isProperlyLooselyConstrained` establishes existence of an optimal e-class for every `IsProperlyLooselyConstrained X H`.
2. In the proof (`Papers/arxiv-2412.21125/LooseCone.lean`, `LooseCompact.lean`, `LooselyConstrained.lean`), we project $\Phi = (\Phi', \Phi'')$ orthogonally onto $\operatorname{Span}(\Phi(\mathcal{X}))$ to form a *minimal* tight constraint $\Psi$, prove closedness of the projected slack cone `KCone` using homogeneous Farkas duality (`isClosed_proj_pairCone` via `PaperLib`'s `Matrix.farkas_homogeneous`), and extract the limiting dual parameter in `KCone ∩ lambdaSet Ψ X` via `exists_limit_proj_lambdaSet`. Every Section 10.2 heavy-tailed application (`HeavyTailMean.lean`) verifies `IsProperLooseConstraintPair` directly.

## Source & Attribution

- **Title**: *Optimal e-value testing for properly constrained hypotheses*
- **Author(s)**: Eugenio Clerico
- **Copyright**: Copyright © 2025 Eugenio Clerico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.21125 (`arXiv:2412.21125v3`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, lemmas, propositions, theorems, corollaries, counterexamples, extensions, and algorithmic mean-estimation applications from `main.tex` (`arXiv:2412.21125v3`), built on canonical carriers from Mathlib, TauCeti, and PaperLib (`EuclideanSpace ℝ (Fin n)`, `ProbabilityMeasure`, `intrinsicInterior`, `TauCeti.polyhedron`, `InformationTheory.klDiv`, `Matrix.farkas_homogeneous`, `Matrix.farkas_affine`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`).
- **Statement notes / formalization notes**: Three minor statement-level discrepancies identified in `main.tex` (`lemma:convP`, `lemma:gru`, `prop:loosely`) are equipped with explicit counterexamples (under standard Lean axioms) and adjusted formulations in `## Formalization Notes`; all downstream theorems and Section 10 applications are proved in full.

## Module Map

| Module | Paper Coverage | Main Declarations (`Papers.arxiv_2412_21125.*`) |
|:--- |:--- |:--- |
| [../arxiv-2412.21125.lean](Papers/arxiv_2412_21125/) | Root umbrella | Re-exports all 15 modules below |
| [Defs.lean](Papers/arxiv_2412_21125/Defs.lean) | §1.2, §2–§5, §7–§9 | `probSpace`, `probPhi`, `IsHypothesis`, `IsEVariable`, `TestingStrategy`, `IsMajorisingEClass`, `IsOptimalEClass`, `IsProperlyConstrained`, `dualEClass`, `IsMatchingSet`, `IsProperlyLooselyConstrained`, `looseDualEClass` |
| [TestingGame.lean](Papers/arxiv_2412_21125/TestingGame.lean) | §2–§3, App. A | `prop_game`, `lemma_maxopt`, `cor_nonex`, `lemma_finopt`, `lemma_countopt`, `prop_nonex` |
| [ConvexGeometry.lean](Papers/arxiv_2412_21125/ConvexGeometry.lean) | App. B (`app:linalg`, `app:convex`) | `lemma_ludovic`, `lemma_boundedL`, `lemma_car`, `cor_Yfinsupp`, `lemma_dimaff`, `lemma_convP_zero_mem`, `lemma_convP_ae`, `lemma_convP`, `lemma_convP_borel_counterexample`, `lemma_relintsupp`, `lemma_span` |
| [ProperlyConstrained.lean](Papers/arxiv_2412_21125/ProperlyConstrained.lean) | §4, §5 (`lemma:dualmax`), §7 | `lemma_finicovpro`, `lemma_prored`, `lemma_prominiff`, `lemma_prominc`, `lemma_profull`, `lemma_dualmax`, `lemma_Hsfic`, `lemma_comsupp`, `lemma_finprocont` |
| [SimplexPolytope.lean](Papers/arxiv_2412_21125/SimplexPolytope.lean) | §6 & App. C support | `compact_polyhedron_eq_convexHull_extremePoints`, `simplexToProb`, `exists_fullSupport_expect_eq_one_of_maximal`, `exists_polyhedron_of_isLooseConstraintPair` |
| [FiniteDomain.lean](Papers/arxiv_2412_21125/FiniteDomain.lean) | §5–§7 (`prop:genspan`, finite case) | `hypOrth`, `lemma_finspan`, `prop_findualopt`, `prop_genspan`, `dualEClass_eq_dualEClassOf` |
| [OptimalDual.lean](Papers/arxiv_2412_21125/OptimalDual.lean) | §5 (`thm:dualopt`), §8 | `lemma_intlbd`, `lemma_LFclo`, `lemma_mincomp`, `cor_seccomp`, `lemma_Dilemma`, `prop_compdualopt`, `thm_dualopt` |
| [InformationProjection.lean](Papers/arxiv_2412_21125/InformationProjection.lean) | App. C (`lemma:logE`, `lemma:gru`, `lemma:loosefin`) | `expectELog`, `lemma_logE`, `klMinimizerRatio`, `lemma_gru`, `lemma_gru_unique_of_fullSupport`, `lemma_gru_minimizer_nonunique_counterexample`, `lemma_loosefin` |
| [BoundedMean.lean](Papers/arxiv_2412_21125/BoundedMean.lean) | §10.1 (`sec:meanbounded`) & §4 | `probL1`, `meanHyp`, `meanConstraint`, `mean_mem_convexHull`, `optimalEClass_meanHyp`, `boundedMeanConfSet`, `boundedMeanConfSeq_valid`, `optimalEClass_coinBetting` |
| [RestrictedTesting.lean](Papers/arxiv_2412_21125/RestrictedTesting.lean) | §9.1 (`sec:finitely`, `lemma:X0`) | `supportUnion`, `lemma_X0`, `restrictedGameAccepts`, `restrictedTesting_valid`, `extendEVarOutside_mem_eVars` |
| [LooseCone.lean](Papers/arxiv_2412_21125/LooseCone.lean) | §9.2 & App. C conic projection | `exists_tightConstraint_from_properLoose`, `looseDualEClass_subset_maxEVars`, `isProperLooseConstraintPair_restrict_of_isMatchingSet`, `isClosed_proj_pairCone`, `exists_limit_proj_lambdaSet` |
| [LooseCompact.lean](Papers/arxiv_2412_21125/LooseCompact.lean) | §9.2 & App. C compact case | `looseDualEClass_isMajorising_of_isCompact_properLoose`, `prop_comp_loosely` |
| [LooselyConstrained.lean](Papers/arxiv_2412_21125/LooselyConstrained.lean) | §9.2 (`prop:loosely`) & App. C | `prop_loosely`, `exists_optimalEClass_of_isProperlyLooselyConstrained` |
| [LooseCounterexamples.lean](Papers/arxiv_2412_21125/LooseCounterexamples.lean) | §9.2 remarks & App. C formalization notes | `prop_loosely_nonproper_counterexample`, `looseLambda_unbounded_of_isProperLooseConstraintPair`, `looseConstraint_nonempty_zero_not_mem_convexHull`, `looseConstraint_nonrestrictable_example` |
| [HeavyTailMean.lean](Papers/arxiv_2412_21125/HeavyTailMean.lean) | §10.2 (`sec:heavy`) | `secondMomentHyp`, `heavyTailEllipse`, `optimalEClass_heavyTail1D`, `heavyTailConfSet`, `heavyTailConfSeq_valid`, `nonCenteredMomentHyp`, `optimalEClass_nonCenteredMoment`, `centeredMomentHyp`, `optimalEClass_centeredMoment` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_21125'
lake exe axioms --module 'Papers.arxiv_2412_21125'
```
