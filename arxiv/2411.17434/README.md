# Recovering a Group from Few Orbits (`arXiv:2411.17434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Recovering a group from few orbits* by Dustin G. Mixon and Brantley Vose (`arXiv:2411.17434v1`, November 2024; journal version published in *Applied and Computational Harmonic Analysis*, 2026, DOI: `10.1016/j.acha.2025.101836`). All declarations live inside `namespace Papers.arxiv_2411_17434` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Intermediate Preservation Hypothesis in the Proof of Theorem 2.12 (Two-Orbit Theorem)

- **Source location**: *Recovering a group from few orbits* (`arXiv:2411.17434v1`), Section 2 (*Recovering the abstract group*), proof of Theorem 2.12 (Two-Orbit Theorem).
- **Note**: In the proof of Theorem 2.12, the authors assume only that $(v, w) \in V \times V$ satisfies $G \cong \mathrm{Aut}(G(v + iw))$ and $|Gv| = |Gw| = |G|$ when defining
  $$\alpha \colon \mathrm{Aut}(Gv \cup Gw) \to \mathrm{Aut}(G(v + iw)), \qquad \alpha(\sigma)(x + iy) := \sigma(x) + i\sigma(y),$$
  and concluding that $\alpha(\sigma) \in \mathrm{Aut}(G(v + iw))$ for every $\sigma \in \mathrm{Aut}(Gv \cup Gw)$. While $x + iy \mapsto Mx + iMy$ is indeed a unitary extension to $V_{\mathbb{C}} = V \oplus iV$ of any orthogonal extension $M \in \mathrm{O}(V)$ of $\sigma$, the assumptions $G \cong \mathrm{Aut}(G(v + iw))$ and $|Gv| = |Gw| = |G|$ alone do not guarantee that $\sigma(x) + i\sigma(y)$ maps the single orbit $G(v + iw)$ into itself. For example, let $V = \mathbb{C} \cong \mathbb{R}^2$ with its standard Euclidean inner product, let $G = \{\pm 1\} \le \mathrm{O}(V)$, and let $v = 1$, $w = i$. Writing elements $x + iy \in V_{\mathbb{C}} = V \oplus iV$ as pairs $(x, y) \in V \times V$, we have:
  1. $|Gv| = |\{\pm 1\}| = 2 = |G|$, $|Gw| = |\{\pm i\}| = 2 = |G|$, and $|G(v, w)| = |\{\pm(1, i)\}| = 2 = |G|$;
  2. $\mathrm{Aut}(G(v, w)) = \{\pm 1\} \cong G$ (any unitary automorphism of $\{\pm(1, i)\}$ acts as $\pm 1$ on $(1, i)$);
  3. however, complex conjugation $z \mapsto \overline{z}$ is an orthogonal reflection in $\mathrm{O}(V)$ preserving $Gv \cup Gw = \{\pm 1, \pm i\}$ and hence defines an element $\sigma \in \mathrm{Aut}(Gv \cup Gw)$, whereas $(\sigma(v), \sigma(w)) = (1, -i) \notin \{\pm(1, i)\} = G(v, w)$.
- **Formalization & Repair**:
  - The counterexample above is formalized in `Papers.arxiv_2411_17434.twoOrbit_proof_hypotheses_insufficient` ([`TwoOrbit.lean`](Papers/arxiv_2411_17434/TwoOrbit.lean)).
  - Theorem 2.12 itself remains true as stated because the additional non-degeneracy conditions $\|v\| \neq \|w\|$ (in nontrivial spaces) and $\langle v, w \rangle \neq \langle v, hw \rangle$ for all $h \in G \setminus \{1\}$ are also generic in $V \times V$. Adding these two generic conditions (`isTwoOrbitCompatible_of_nondegenerate`, `generic_isTwoOrbitCompatible`) ensures that every $\sigma \in \mathrm{Aut}(Gv \cup Gw)$ acts on $gv$ and $gw$ by a common group element $h \in G$, so $\alpha(\sigma)$ maps $G(v + iw)$ bijectively onto itself and yields the isomorphism $G \cong \mathrm{Aut}(Gv \cup Gw)$ (`twoOrbitToComplexOrbitAut`, `generic_twoOrbitToSubsetAut_bijective`, `generic_twoOrbitToSubsetAut_mulEquiv`, `two_orbit_determines_group` in [`TwoOrbit.lean`](Papers/arxiv_2411_17434/TwoOrbit.lean)).

## Source & Attribution

- **Title**: *Recovering a group from few orbits*
- **Author(s)**: Dustin G. Mixon, Brantley Vose
- **Copyright**: Copyright © 2024 Dustin G. Mixon, Brantley Vose (preprint `arXiv:2411.17434v1`, retained under CC BY 4.0; journal version published in *Applied and Computational Harmonic Analysis*, 2026).
- **Source**: https://arxiv.org/abs/2411.17434v1 (`arXiv:2411.17434v1`, submitted 2024-11-26); journal DOI: https://doi.org/10.1016/j.acha.2025.101836 (*Applied and Computational Harmonic Analysis*, 2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

The top-level umbrella module [`Papers/arxiv_2411_17434.lean`](Papers/arxiv_2411_17434/) exports nine modules covering all definitions, lemmas, propositions, theorems, and corollaries of the paper:

| Module | Source Section & Results | Key Formalized Results |
|:--- |:--- |:--- |
| [`Genericity.lean`](Papers/arxiv_2411_17434/Genericity.lean) | Section 1.2 (Conventions and preliminaries) | Open dense topological genericity (`IsGeneric`, `IsGenericCond`), finite intersections, homeomorphism invariance, and real-analytic/multivariate polynomial nonvanishing (`isGeneric_mvPolynomial_eval_ne_zero`, `isGeneric_inner_self_ne_zero_of_I_ne_zero`, `isGeneric_inner_self_ne_zero_of_I_eq_zero`, `isGeneric_inner_prod_ne_zero`, `isGeneric_norm_ne_norm`). |
| [`SubsetAut.lean`](Papers/arxiv_2411_17434/SubsetAut.lean) | Section 1.2, Section 2 (Lemma 2.2) | Subset automorphism group $\mathrm{Aut}(S)$ (`subsetAut`), field extension degree $[\mathbb{C} : F]$ (`complexExtDegree`), generic orbit cardinality $|Gv| = |G|$ (`generic_natCard_orbit_eq`), and prime-order orbit recovery (`mulEquiv_of_prime_natCard_orbit`). |
| [`Digraphs.lean`](Papers/arxiv_2411_17434/Digraphs.lean) | Section 1.2, Section 2 (Gram & Cayley digraphs) | Edge-labeled directed graphs (`EdgeLabeledDigraph`), label-preserving automorphisms (`LabelPreservingAut`), Gram digraphs (`gramGraph`), complete Cayley digraphs (`completeCayleyGraph`), and $\mathrm{Aut}_{\mathrm{label}}(\mathrm{Cay}(G)) \cong G$ (`labelPreservingAutCompleteCayleyMulEquiv`). |
| [`GramGraph.lean`](Papers/arxiv_2411_17434/GramGraph.lean) | Section 2 (Theorem 2.5, Theorem 2.6, Conjecture 2.7) | Gram graph characterization (`generic_gramGraph_iso_cayleyLambdaGraph`), complex One-Orbit Theorem (`one_orbit_gramGraph_determines_group`, `generic_orbitToSubsetAut_bijective`, `generic_orbitToSubsetAut_mulEquiv`), and Conjecture 2.7 stated as a `Prop` predicate (`RealGramGraphDeterminesGroup`). |
| [`TwoOrbit.lean`](Papers/arxiv_2411_17434/TwoOrbit.lean) | Section 2 (Theorem 2.12) | Hermitian complexification $V_{\mathbb{C}} = V \oplus iV$ (`Complexification`), two-orbit compatibility (`IsTwoOrbitCompatible`, `generic_isTwoOrbitCompatible`), Two-Orbit Theorem (`generic_twoOrbitToSubsetAut_bijective`, `generic_twoOrbitToSubsetAut_mulEquiv`, `two_orbit_determines_group`), and a counterexample illustrating the additional generic hypotheses needed in the proof of Theorem 2.12 (`twoOrbit_proof_hypotheses_insufficient`). |
| [`MultiOrbit.lean`](Papers/arxiv_2411_17434/MultiOrbit.lean) | Section 3.1 (Lemma 3.1, Theorem 3.2) | Orbit Pairing Lemma (`orbitPairNearest`, `generic_orbit_pairing`) and Multi-Orbit Theorem for $k \ge [\mathbb{C} : F]$ generic orbits (`generic_multiOrbitToSubsetAut_bijective`, `generic_multiOrbitToSubsetAut_mulEquiv`). |
| [`OrbitSpan.lean`](Papers/arxiv_2411_17434/OrbitSpan.lean) | Section 3.2 (Lemma 3.3) | Regular representation orbit maps (`exists_intertwiningMap_regTuple_eq`, `range_intertwiningMap_regTuple_eq_span`), Maschke simple multiplicities (`repMultiplicity`, `exists_isotypic_iso_fdRep`, `exists_isotypic_equiv_directSum`), and minimum nontrivial representation dimension $r$ (`minNontrivialRepDim`). |
| [`OrbitSpanEquiv.lean`](Papers/arxiv_2411_17434/OrbitSpanEquiv.lean) | Section 3.2 (Theorem 3.4) | Concrete recovery threshold (`SatisfiesConcreteRecoveryThreshold`, `satisfiesConcreteRecoveryThreshold_iff_nat`, `satisfiesConcreteRecoveryThreshold_iff_real_sup`) and the four-way equivalence on generic orbit-span codimension (`orbit_span_codim_tfae`). |
| [`ConcreteRecovery.lean`](Papers/arxiv_2411_17434/ConcreteRecovery.lean) | Section 3.2 (Corollary 3.5) | Concrete group recovery (`exists_ne_subgroup_same_orbits_of_not_threshold`, `generic_orthogonal_trivial_of_threshold`, `generic_mem_subgroup_iff_orbit_and_orthogonal`, `generic_subgroup_eq_of_orbits_eq`, `forall_subgroup_generic_eq_of_orbits_eq`). |

## Notes

- Conjecture 2.7 (the real Gram graph conjecture) is an open problem in the source paper and is formalized as a `Prop` definition (`RealGramGraphDeterminesGroup`) rather than an assumed axiom.
- Illustrative planar examples in Sections 1.1 and 2 (Figures 1–3) are covered by the general theorems for finite subgroups of $\mathrm{O}(V)$ and $\mathrm{U}(V)$.
- Corollary 3.5(b) is provided both as a concrete subgroup characterization (`generic_mem_subgroup_iff_orbit_and_orthogonal`), as uniform uniqueness over subgroups fixing the orthogonal complement (`generic_subgroup_eq_of_orbits_eq`), and unconditionally for each finite subgroup $H \le \mathrm{Aut}(V)$ without any orthogonal-complement hypothesis on $H$ (`forall_subgroup_generic_eq_of_orbits_eq`).
- See `## Formalization Notes` above for a note on the intermediate hypotheses in the proof of Theorem 2.12 (Two-Orbit Theorem).
