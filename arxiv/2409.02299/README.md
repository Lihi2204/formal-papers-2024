# $\mathcal{C}$-Semigroups with Its Induced Order (`arXiv:2409.02299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *$\mathcal{C}$-semigroups with its induced order* by Daniel Marín-Aragón and Raquel Tapia-Ramos (`arXiv:2409.02299v1`).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing *$\mathcal{C}$-semigroups with its induced order* by Daniel Marín-Aragón and Raquel Tapia-Ramos (`arXiv:2409.02299v1`, `template.tex`). Each item cites the compiled source location in `arXiv:2409.02299v1`, provides a Lean 4 counterexample on genuine integer polyhedral cones and $\mathcal{C}$-semigroups satisfying all standing assumptions of the paper, and identifies the amended statement proved in `Papers.arxiv_2409_02299`.

---

### 1. Example 2 (`template.tex` lines 154–156, `arXiv:2409.02299v1`)

- **Source statement**: For the cone $\mathcal{C} \subseteq \mathbb{N}^2$ spanned by $(1, 0)$ and $(1, 1)$ and the $\mathcal{C}$-semigroup
  $$S = \mathcal{C} \setminus \{(1, 0), (1, 1), (2, 0), (2, 2), (3, 0), (3, 1), (4, 0)\},$$
  Example 2 writes that $(3, 0) \in \mathfrak{F}(S)$ and $(3, 0) \notin F(S)$.
- **Note**: Because $(4, 0) \in \mathcal{H}(S)$ and $(4, 0) - (3, 0) = (1, 0) \in \mathcal{C}$, we have $(3, 0) \leq_{\mathcal{C}} (4, 0)$ with $(3, 0) \neq (4, 0)$, so $(3, 0)$ is not maximal in $\mathcal{H}(S)$ with respect to $\leq_{\mathcal{C}}$ and therefore $(3, 0) \notin \mathfrak{F}(S)$.
- **Lean counterexample (`FrobeniusInvariants.lean`)**:
  - `Papers.arxiv_2409_02299.isCSemigroup_exampleTwoSemigroup`
  - `Papers.arxiv_2409_02299.notMem_frobeniusSet_exampleTwo_three_zero`
- **Amended statement (`FrobeniusInvariants.lean`)**: On this same $\mathcal{C}$-semigroup, $\mathfrak{F}(S) = \{(2, 2), (3, 1), (4, 0)\}$ (`frobeniusSet_exampleTwoSemigroup`) and $F(S) = \{(2, 2), (4, 0)\}$ (`termFrobeniusSet_exampleTwoSemigroup`). The gap $(3, 1)$ lies in $\mathfrak{F}(S) \setminus F(S)$ (`mem_frobeniusSet_exampleTwo_three_one`, `notMem_termFrobeniusSet_exampleTwo_three_one`), confirming the intended strict inclusion $F(S) \subsetneq \mathfrak{F}(S)$ (`termFrobeniusSet_ssubset_frobeniusSet_exampleTwo`).

---

### 2. Definition of the Associated Weight Set $W$ (`template.tex` line 190, `arXiv:2409.02299v1`)

- **Source statement**: Given a $\mathcal{C}$-semigroup $S$ and weight plane $\Pi_x = \{v \in \mathbb{N}^p \mid w(v) = x\}$, line 190 defines
  $$x \in W \iff S \cap \Pi_x \neq \emptyset \ \& \ S \cap \Pi_x \cap \mathfrak{F} = \emptyset.$$
- **Note**: By Definition 1, $\mathfrak{F}(S) \subseteq \mathcal{H}(S) = \mathcal{C} \setminus S$, so $S$ and $\mathfrak{F}(S)$ are disjoint. Consequently, $S \cap \Pi_x \cap \mathfrak{F}(S) = \emptyset$ holds identically for every $x \in \mathbb{N}$, and on the $\mathcal{C}$-semigroup $S = \mathcal{C} \setminus \{(1, 1), (2, 2)\}$ of Example 3 (lines 200–202) the literal formula gives $W = \mathbb{N}$ (since $(4, 0) \in S \cap \Pi_4$) rather than $\mathbb{N} \setminus \{4\}$.
- **Lean counterexample (`WeightSets.lean`)**:
  - `Papers.arxiv_2409_02299.inter_weightPlane_inter_frobeniusSet_eq_empty`
  - `Papers.arxiv_2409_02299.literalWeightSet_exampleOneSemigroup_eq_univ`
- **Amended statement (`WeightSets.lean`)**: Dropping the redundant $S \cap {}$ in the second clause defines
  $$x \in W(S) \iff S \cap \Pi_x \neq \emptyset \ \land \ \Pi_x \cap \mathfrak{F}(S) = \emptyset$$
  (`associatedWeightSet`), which satisfies all four listed properties (`zero_mem_associatedWeightSet`, `not_bddAbove_associatedWeightSet`, `finite_compl_associatedWeightSet_of_dim_eq`) and evaluates to $\mathbb{N} \setminus \{4\}$ on Example 3 (`associatedWeightSet_exampleOneSemigroup`, `not_addClosed_associatedWeightSet_exampleOne`).

---

### 3. Unboundedness of Quasi-Elasticity (Proposition 4 & Corollary 1, `template.tex` lines 212–238, `arXiv:2409.02299v1`)

- **Source statement**: Proposition 4 ("Let $\mathcal{C}$ be a cone then $\rho$ is not bounded") and Corollary 1 ("Given a cone $\mathcal{C}$ we can find a sequence $S_k$, $k \in \mathbb{N}$, of $\mathcal{C}$-semigroups such that $\lim_{k \to \infty} \rho(S_k) = \infty$") quantify over arbitrary integer polyhedral cones $\mathcal{C} \subseteq \mathbb{N}^p$, and line 219 in the proof of Proposition 4 forms the set $(\mathcal{C}_1 \setminus \{f_1\}) \cup (\mathcal{C}_3 \setminus \{f_3\})$ where $\mathcal{C}_i = f_i + \mathcal{C}$.
- **Note**:
  1. When $\dim \mathcal{C} \leq 1$ — for instance $\mathcal{C} = \mathbb{N}$ in $p = 1$, or the diagonal ray $\mathcal{C} = \mathbb{N}(1, 1) \subseteq \mathbb{N}^2$ in $p = 2$ — the cone order $\leq_{\mathcal{C}}$ is a total order on $\mathcal{C}$. Every proper $\mathcal{C}$-semigroup therefore has a singleton Frobenius set $\mathfrak{F}(S) = \{f\}$, giving $\rho(S) = w(f) / w(f) = 1$ (and $\rho(\mathcal{C}) = 0$), so $\rho$ is bounded above by $1$.
  2. In line 219, $(\mathcal{C}_1 \setminus \{f_1\}) \cup (\mathcal{C}_3 \setminus \{f_3\})$ omits $0$ and misses infinitely many lattice points along the boundary rays of $\mathcal{C} = \mathbb{N}^2$, so its complement in $\mathcal{C}$ is infinite rather than finite.
- **Lean counterexamples (`WeightSets.lean`)**:
  - `Papers.arxiv_2409_02299.quasiElasticity_eq_one_of_dim_le_one`
  - `Papers.arxiv_2409_02299.bddAbove_quasiElasticity_top_fin_one`
  - `Papers.arxiv_2409_02299.bddAbove_quasiElasticity_diagRayCone`
  - `Papers.arxiv_2409_02299.infinite_compl_shiftedConeUnion_fin_two`
- **Amended statement (`WeightSets.lean`)**: Whenever $2 \leq \dim \mathcal{C}$, $\mathcal{C}$ possesses at least two distinct extremal rays (`two_le_dim_iff_exists_ne_extremalRay`), and the explicit construction `twoRaySemigroup` yields genuine $\mathcal{C}$-semigroups $S_k$ with $\lim_{k \to \infty} \rho(S_k) = \infty$ (`exists_seq_tendsto_quasiElasticity_atTop`, `not_bddAbove_quasiElasticity_of_two_le_dim`). Combining both directions establishes the exact characterization that $\rho$ is unbounded on $\mathcal{C}$ if and only if $2 \leq \dim \mathcal{C}$ (`not_bddAbove_quasiElasticity_iff_two_le_dim`).

---

### 4. Idemaxial Halfspace Formula and Frobenius Order Bounds (Definition 5 & Proposition 5, `template.tex` lines 245–263, `arXiv:2409.02299v1`)

- **Source statements**:
  1. Definition 5 (line 246) defines an idemaxial semigroup via
     $$S = \Bigl(\bigcup_{i \geq 1} (\mathcal{C} \cap \pi_i)\Bigr) \cup \{x \in \mathcal{C} : x \cdot y > 0,\, y \in \pi_F\},$$
     where $\pi_F$ is the hyperplane through $\phi_i^{-1}(F_i)$ on each extremal ray $\tau_i$.
  2. Proposition 5 (line 258) states $\mathfrak{F}(S) \subseteq \{x \in \mathcal{C} \setminus S : x \geq_S \pi_1,\, x \leq_S \pi_2\}$, where $\pi_1$ contains $\Phi^{-1}(c_i) - \Phi^{-1}(m_i)$ and $\pi_2$ contains $\Phi^{-1}(c_i)$.
- **Discrepancies**:
  1. On $\mathcal{C} = \mathbb{N}^2$ with $S_1 = S_2 = \langle 3, 5 \rangle$ ($F = 7$, $\pi_7 = \{y \in \mathbb{Q}^2 \mid y_0 + y_1 = 7\}$), reading $y \in \pi_F$ existentially makes $x \cdot y > 0$ hold for $x = (1, 0)$ via $y = (7, 0)$, which would place the gap $(1, 0)$ into $S$ and contradict $S \cap \tau_1 \simeq \langle 3, 5 \rangle$; reading $y \in \pi_F$ universally makes $x \cdot y > 0$ fail for $x = (8, 0) \in S$ via $y = (-1, 8) \in \pi_7$.
  2. In Proposition 5 on $\mathcal{C} = \mathbb{N}^2$ with $S_1 = S_2 = \langle 3, 5 \rangle$ ($c_i = 8$, $m_i = 3$, $\pi_1 = \pi_5$, $\pi_2 = \pi_8$), the Frobenius element $f = (7, 0) \in \mathfrak{F}(S)$ satisfies neither $z \leq_S f$ for any $z \in \pi_5 \cap \mathbb{N}^2$ (which would force $f - z = (2, 0) \in S$) nor $f \leq_S y$ for any $y \in \pi_8 \cap \mathbb{N}^2$ (which would force $y - f \in \{(1, 0), (0, 1)\}$ to lie in $S$). Moreover, if the axial functional $\alpha$ takes non-integer values on $\mathcal{C}$, elements of $\mathfrak{F}(S)$ and $\mathrm{PF}(S)$ can lie at non-integer rational levels (for example, $(7, 1)$ at level $\alpha(7, 1) = 20/3$ in the cone generated by $(1, 0)$ and $(2, 3)$), and even when $\alpha(\mathcal{C}) \subseteq \mathbb{N}$, a $5$-dimensional Reeve-style cone shows that $f \in \mathfrak{F}(S)$ need not admit $z \in \pi_1 \cap \mathcal{C}$ with $z \leq_{\mathcal{C}} f$ unless $\mathcal{C}$ admits degree-$1$ decomposition.
- **Lean counterexamples (`Idemaxial.lean`)**:
  - `Papers.arxiv_2409_02299.dot_product_existential_discrepancy_figureTwo`
  - `Papers.arxiv_2409_02299.dot_product_universal_discrepancy_figureTwo`
  - `Papers.arxiv_2409_02299.figureTwoOrthant_semigroupLE_counterexample`
  - `Papers.arxiv_2409_02299.exists_integral_not_exists_cone_le_sub_multiplicity`
  - `Papers.arxiv_2409_02299.pseudoFrobenius_hyperplanes_ssubset_nonintegral`
- **Amended statements (`Idemaxial.lean`)**:
  - Defining the open halfspace beyond $\pi_F$ by $\alpha(x) > F$ for the axial functional $\alpha \in (\mathbb{Q}^p)^*$ satisfying $\alpha(v_i) = 1$ on each primitive ray generator (`IsAxialFunctional`, `idemaxialSemigroup`) agrees with Figure 2 and recovers $S \cap \tau_i \simeq S_0$ on every extremal ray (`rayNumericalSemigroup_idemaxialSemigroup`).
  - For every idemaxial $\mathcal{C}$-semigroup, $\mathfrak{F}(S)$ satisfies the unconditional hyperplane slab bound $c_i - m_i \leq \alpha(x) \leq c_i$ (`IsIdemaxialCSemigroup.frobeniusSet_subset_slab`); when $\alpha(\mathcal{C}) \subseteq \mathbb{N}$, the upper cone-order bound $\exists y \in \pi_2 \cap \mathcal{C},\, f \leq_{\mathcal{C}} y$ holds (`IsIdemaxialCSemigroup.exists_cone_ge_conductor_of_integral`), and under degree-$1$ peeling both cone-order bounds hold (`IsIdemaxialCSemigroup.exists_cone_bounds_of_unitStep`, instantiated on both two-dimensional $\langle 3, 5 \rangle$ examples in `exists_cone_bounds_figureTwoOrthant` and `exists_cone_bounds_figureTwoDiag`).
  - For Proposition 6, the inclusion $\bigcup_{q \in \mathrm{PF}(S_i)} (\pi_q \cap \mathcal{C}) \subseteq \mathrm{PF}(S)$ holds unconditionally (`IsIdemaxialCSemigroup.pseudoFrobenius_hyperplanes_subset`), and exact equality holds whenever $\alpha(\mathcal{C}) \subseteq \mathbb{N}$ (`IsIdemaxialCSemigroup.pseudoFrobeniusSet_eq_of_integral`).

---

### 5. Extended Conductor, Sporadic Set, and Cone Dimension in Section 5 (`template.tex` lines 280–285, `arXiv:2409.02299v1`)

- **Source statement**: Lines 280–285 define
  $$c(S) = |\{a \in \mathcal{C} : a \leq b \text{ for some } b \in H(S)\}|, \qquad n(S) = |\{a \in S : a \leq b \text{ for some } b \in H(S)\}|,$$
  and pose the inequality $e(S) n(S) \geq p c(S)$.
- **Discrepancies**:
  1. Line 61 sets the convention that bare $\leq$ denotes the induced semigroup order $\leq_S$. However, if $a \in S$ and $a \leq_S b$ (meaning $b - a \in S$), closure of $S$ under addition forces $b = a + (b - a) \in S$, contradicting $b \in H(S) = \mathcal{C} \setminus S$. Under $\leq_S$, the set $\{a \in S : \exists b \in H(S),\, a \leq_S b\}$ is identically empty, so $n(S) = 0$ and $e(S) n(S) = 0 < p c(S)$ for every proper $\mathcal{C}$-semigroup when $p \geq 1$.
  2. Even with the cone order $\leq_{\mathcal{C}}$ from the cited paper of Bilen and Sakran (2023, `arXiv:2306.05530`), multiplying $c(S)$ by the ambient coordinate dimension $p$ fails when $\dim \mathcal{C} < p$: for $\mathcal{C} = \mathbb{N}(1, 0) \subseteq \mathbb{N}^2$ and $S = \langle (2, 0), (3, 0) \rangle$, we have $H(S) = \{(1, 0)\}$, $e(S) = 2$, $n(S) = 1$, and $c(S) = 2$, so $e(S) n(S) = 2 < 4 = 2 c(S)$.
- **Lean counterexamples (`ExtendedWilf.lean`)**:
  - `Papers.arxiv_2409_02299.sporadicSet_semigroupLE_eq_empty`
  - `Papers.arxiv_2409_02299.exists_not_isExtendedWilf_dim_lt`
- **Amended definitions (`ExtendedWilf.lean`)**: Defining `extendedConductorSet` and `extendedSporadicSet` via the cone order `SemigroupLE C` ($\leq_{\mathcal{C}}$) and requiring full cone dimension `AffineAddMonoid.dim C = p` in `IsExtendedWilf` and `GeneralExtendedWilfConjecture` yields $c(S) = |\mathcal{H}(S)| + n(S)$ (`IsCSemigroup.extendedConductor_eq_gapCard_add_sporadic`), specializes at $p = 1$ to classical `AddSubmonoid.WilfConjecture` (`GeneralExtendedWilfConjecture.wilfConjecture`), and holds on `exampleOneSemigroup` (`isExtendedWilf_exampleOneSemigroup`).

## Source & Attribution

- **Title**: *C-semigroups with its induced order*
- **Author(s)**: Daniel Marín-Aragón, Raquel Tapia-Ramos
- **Copyright**: Copyright © 2024 D. Marín-Aragón, R. Tapia-Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02299 (`arXiv:2409.02299v1`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all definitions, lemmas, propositions, corollaries, and concrete examples across Sections 2–5 of `arXiv:2409.02299v1` inside `namespace Papers.arxiv_2409_02299`.
- **Open conjecture in Section 5**: The General Extended Wilf's conjecture posed in Section 5 (`e(S) n(S) ≥ p c(S)`) is an open problem and is formalized as a `Prop` predicate (`GeneralExtendedWilfConjecture`), accompanied by unconditional proofs of finiteness, the partition formula `c(S) = |gapSet C S| + n(S)`, specialization at `p = 1` to classical `AddSubmonoid.WilfConjecture`, and verification on concrete two-dimensional $\mathcal{C}$-semigroups.
- **Algorithm 1**: Algorithm 1 is an imperative pseudocode routine illustrating finiteness of the multiplicity set $\mathfrak{m}(S)$; its mathematical content is captured by the proved finiteness theorem `IsCSemigroup.finite_multiplicitySet` and minimal-generator equality `IsCSemigroup.minimalGenerators_eq_multiplicitySet`.
- **Source discrepancies**: Minor statement and example discrepancies identified in `arXiv:2409.02299v1` are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Structure & Source Correspondence

All modules are re-exported by the umbrella file [`Papers/arxiv_2409_02299.lean`](Papers/arxiv_2409_02299/):

| Module | Source Section (`template.tex`) | Mathematical Content |
|:--- |:--- |:--- |
| [`ConeSemigroup.lean`](Papers/arxiv_2409_02299/ConeSemigroup.lean) | Section 2 (lines 55–116) & ray preliminaries (lines 178, 242) | Integer polyhedral cones `IsIntegerPolyhedralCone` in $\mathbb{N}^p$, finite integral halfspace presentations, extremal rays `IsExtremalRay` and primitive generators `rayGenerator`, $\mathcal{C}$-semigroups `IsCSemigroup`, induced order `SemigroupLE` ($\leq_S$ and $\leq_{\mathcal{C}}$), multiplicity set $\mathfrak{m}(S)$, Frobenius set $\mathfrak{F}(S)$, finiteness of $\mathfrak{m}(S)$ (Proposition 1), $\mathrm{msg}(S) = \mathfrak{m}(S)$ (Proposition 2), and ray numerical semigroups `rayNumericalSemigroup`. |
| [`FrobeniusInvariants.lean`](Papers/arxiv_2409_02299/FrobeniusInvariants.lean) | Section 2 (lines 117–175) | Pseudo-Frobenius set $\mathrm{PF}(S)$ and $\mathfrak{F}(S) \subseteq \mathrm{PF}(S)$ (Lemma 1), strict inclusion witness `exampleOneSemigroup` (Example 1), Apéry set $\mathrm{Ap}(S, b)$ and $\mathfrak{F}(S) \subseteq \mathrm{Ap}(S, b) - b$ (Definition 2, Lemma 2), term-order Frobenius set $F(S)$ via `MonomialOrder (Fin p)` and $F(S) \subseteq \mathfrak{F}(S)$ (Proposition 3), and strict inclusion witness `exampleTwoSemigroup` (Example 2). |
| [`WeightSets.lean`](Papers/arxiv_2409_02299/WeightSets.lean) | Section 3 (lines 176–239) | Weight sets $w(A)$, weight planes $\Pi_t$, associated weight set $W(S)$ (`associatedWeightSet`) and its structural properties, non-semigroup witness $W = \mathbb{N} \setminus \{4\}$ (Example 3), quasi-elasticity $\rho(S)$ (`quasiElasticity`), 1-dimensional rigidity ($\rho(S) = 1$ when $\dim \mathcal{C} \leq 1$), and exact unboundedness characterization $2 \leq \dim \mathcal{C}$ with $\lim_{k \to \infty} \rho(S_k) = \infty$ (Proposition 4, Corollary 1). |
| [`Idemaxial.lean`](Papers/arxiv_2409_02299/Idemaxial.lean) | Section 4 (lines 240–274) | Rigidity of additive equivalences between numerical semigroups, axial hyperplane functionals `IsAxialFunctional` (unique when $\dim \mathcal{C} = p$), idemaxial $\mathcal{C}$-semigroups `idemaxialSemigroup` / `IsIdemaxialCSemigroup` (Definition 5), two-dimensional $\langle 3, 5 \rangle$ examples (Figure 2), Frobenius slab and cone-order bounds with sharpness counterexamples (Proposition 5), and pseudo-Frobenius hyperplane inclusion and integral-functional equality (Proposition 6). |
| [`ExtendedWilf.lean`](Papers/arxiv_2409_02299/ExtendedWilf.lean) | Section 5 (lines 275–289) | Extended conductor `extendedConductor` and extended sporadic count `extendedSporadicCount`, finiteness and partition identity $c(S) = |\mathcal{H}(S)| + n(S)$, open-conjecture predicate `GeneralExtendedWilfConjecture`, specialization at $p = 1$ to `AddSubmonoid.WilfConjecture`, verification on `exampleOneSemigroup`, and cone-order / dimension sharpness witnesses. |
