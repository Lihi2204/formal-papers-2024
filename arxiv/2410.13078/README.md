# Formalization of *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime* (`arXiv:2410.13078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Michael J. Lambert's paper
*"A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an Application to the Logic of
Branching Spacetime"* (`arXiv:2410.13078v1` / `arXiv:2410.13078`, submitted `2024-10-16`).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Michael J. Lambert,
*"A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an Application to the Logic of
Branching Spacetime"*, `arXiv:2410.13078v1` (`arXiv:2410.13078`, `2024-10-16`,
`main.tex`). All counterexamples and amended statements are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Direct Image Membership Equality (Section 2.2, Lemma 2.4(2))

- **Source location**: `arXiv:2410.13078v1`, Section 2.2, Lemma 2.4
  (`main.tex` L510–517, item 2 at L514).
- **Source statement**: For any morphism $f \colon A \to B$ and generalized element
  $\langle a, s \rangle \colon W \to A \times PA$, item (2) states the equality
  $(a \in_A s) = (f(a) \in_B \exists_f(s))$ (written with a minor subscript typo $\in_{PX}$ for
  $\in_B$).
- **Note**: For non-monic morphisms $f \colon A \to B$, membership of $f(a)$ in
  $\exists_f(s)$ means there exists some $a'$ (locally) in $s$ with $f(a') = f(a)$, which need not
  imply $a \in_A s$. In general only the subobject inclusion
  $(a \in_A s) \le (f(a) \in_B \exists_f(s))$ holds, with equality guaranteed when $f$ is a
  monomorphism.
- **Lean counterexample**: `Papers.arxiv_2410_13078.existsImage_memPred_ne_counterexample` (and
  `fin2_to_punit_not_mono`) in `Papers/arxiv_2410_13078/ErrataCounterexamples.lean` takes the
  elementary topos `Type 0` (`Types.classifier.{0}`), $f \colon \mathrm{Fin}\,2 \to \mathrm{PUnit}$,
  $a = 1$, and $s = \{0\}$, where $(a \in_A s)$ is false while $(f(a) \in_B \exists_f(s))$ is true.
- **Sharp amended statements**: `Papers.arxiv_2410_13078.existsImage_memPred_le` (general
  inequality $\le$ for arbitrary $f$) and `Papers.arxiv_2410_13078.existsImage_memPred_of_mono`
  (equality when `Mono f`) in `Papers/arxiv_2410_13078/CategoricalModels.lean`.

---

### 2. Transitivity of Obvious Undividedness Without Prior Choice (Section 3.4, Lemma 3.24)

- **Source location**: `arXiv:2410.13078v1`, Section 3.4, Lemma 3.24
  (`main.tex` L1671–1686).
- **Source statement**: Assuming existence of lower-bounded chain infima (`main.tex` L1672–1673)
  and order density (`main.tex` L1674–1675), for every point event $e$, the relation $\approx_e$
  ("obviously undivided at $e$") is an equivalence relation on $H_e$, citing Fact 46 of Belnap
  (1992, *Synthese* 92, §A.2).
- **Note**: In Belnap (1992), Fact 46 additionally relies on Belnap's Postulate
  5 (the Prior Choice Principle: every nonempty lower-bounded chain in $h_1 \setminus h_2$ has a
  strict lower bound maximal in $h_1 \cap h_2$). Under chain infima and density alone, two histories
  can split along an open stem with no maximal common point, causing $\approx_e$ to fail
  transitivity.
- **Lean counterexample**:
  `Papers.arxiv_2410_13078.obviouslyUndivided_not_equivalence_without_priorChoice` in
  `Papers/arxiv_2410_13078/ErrataCounterexamples.lean` constructs a dense partial order
  `NoPCPWorld` with chain infima (`NoPCPWorld.instDenselyOrdered`, `NoPCPWorld.instHasChainInfima`)
  having bottom event `zero`, two open rays $(0, 1)_A, (0, 1)_B$, and three upper rays
  $[1, 2)_C, [1, 2)_{D_1}, [1, 2)_{D_3}$, together with three histories `hist1`, `hist2`, `hist3`
  satisfying `hist1 ≈_zero hist2` and `hist2 ≈_zero hist3` while `hist1 ∩ hist3 = {zero}`, so
  `¬ (hist1 ≈_zero hist3)`.
- **Sharp amended statements**: `Papers.arxiv_2410_13078.obviouslyUndivided_trans`,
  `Papers.arxiv_2410_13078.obviouslyUndivided_equivalence`, and
  `Papers.arxiv_2410_13078.obviouslyUndividedRel_isEquivRel` in
  `Papers/arxiv_2410_13078/ObviouslyUndivided.lean` include `[HasPriorChoice W]` alongside
  `[HasChainInfima W]` and `[DenselyOrdered W]` (and `DenseBranchingWorld` verifies joint
  satisfiability on a continuous branching spacetime).

---

### 3. Stage Restrictions in Presheaf Forcing of Necessity (Section 4.1, Proposition 4.1(1))

- **Source location**: `arXiv:2410.13078v1`, Section 4.1, Proposition 4.1(1)
  (`main.tex` L1781–1787, item 1 at L1784).
- **Source statement**: For a relation $(X, r)$ and predicate $\phi \colon X \to \Omega$ in a
  presheaf topos $[\mathscr{C}^{\mathrm{op}}, \mathbf{Set}]$, item (1) states that
  $C \Vdash (a \in_X \Box \phi)$ holds if and only if for all $b \in X(C)$ with $a \le_C b$,
  $C \Vdash \phi_C(b)$ (quantifying only at stage $C$).
- **Note**: Because Kripke–Joyal universal and implicational forcing in
  presheaf categories quantifies over all morphisms $f \colon D \to C$ (matching the explicit sieve
  derivation later in `main.tex` Example 4.7, L2113–2123), testing $b \in X(C)$ solely at stage $C$
  is necessary (`presheaf_forces_alexandrovInt_at_stage`) but not sufficient when $X(f) \colon X(C)
  \to X(D)$ is not surjective. (Item (2) for $\Diamond \phi$ holds as written at stage $C$ because
  representable presheaves are projective.)
- **Lean counterexample**: `Papers.arxiv_2410_13078.presheaf_box_stage_only_counterexample` in
  `Papers/arxiv_2410_13078/ErrataCounterexamples.lean` constructs a presheaf `sierpinskiSplitPresheaf`
  on `Fin 2` ($0 \le 1$) with $X(1) = \{\ast\}$, $X(0) = \{\mathrm{false}, \mathrm{true}\}$,
  restriction $\ast \mapsto \mathrm{false}$, the total equivalence relation $r = \top$, and
  subobject $S(1) = \{\ast\}$, $S(0) = \{\mathrm{false}\}$. At stage $C = 1$ and $a = \ast$, every
  $b \in X(1)$ satisfies $\phi_1(b) = \top$, yet $1 \not\Vdash (a \in_X \Box \phi)$ because at
  $0 \to 1$ the element $\mathrm{true} \in X(0)$ is related to $a \cdot f$ and is not in $S(0)$.
- **Sharp amended statement**: `Papers.arxiv_2410_13078.presheaf_forces_alexandrovInt_iff` in
  `Papers/arxiv_2410_13078/PresheafComputations.lean` quantifies over all $f \colon D \to C$ and
  $b \in X(D)$ satisfying $r_D(a \cdot f, b)$.

---

### 4. Subobject Diagram for $H_1$ in the Barcan Converse Countermodel (Section 4.3, Example 4.15)

- **Source location**: `arXiv:2410.13078v1`, Section 4.3, Example 4.15
  (`main.tex` L2521–2585, diagram at L2525–2535 and evaluation at L2566–2574).
- **Source statement**: The left diagram at `main.tex` L2525–2535 defines the subobject
  $H_1 \hookrightarrow H$ on `SimpleWorld` with fibers $H_1(e_1) = \{h_1\}$, $H_1(e_2) = \emptyset$,
  $H_1(e_0) = \{h_1, h_2\}$, and $H_1(e_{-1}) = \{h_1, h_2\}$, and `main.tex` L2566–2573 then writes
  that $\phi_{e_{-1}}(h_2) = \emptyset$ and $(\forall_H \phi)_{e_{-1}} = \emptyset$.
- **Note**: Under the literal displayed diagram where
  $H_1^{\mathrm{lit}}(e) = H_e$ for $e \ne e_2$ (in particular $H_1^{\mathrm{lit}}(e_{-1}) =
  \{h_1, h_2\}$) and $H_1^{\mathrm{lit}}(e_2) = \emptyset$, $h_2$ lies in $H_1^{\mathrm{lit}}(e_{-1})$
  (and there are no non-identity arrows into $e_{-1}$), so $\phi_{e_{-1}}(h_2) = \top$ and
  $(\forall_H \phi)_{e_{-1}} = \top \ne \emptyset$; at stage $e_2$, likewise,
  $(\forall_H \phi)_{e_2} = (\forall_H \Diamond \phi)_{e_2} = \{\beta, \beta\gamma\} \ne
  \emptyset$, so the literal diagram produces no separation at stage $e_2$ (or any stage) either.
  Defining $H_1(e) = \{h \in H_e \mid h = h_1\}$ (the
  subpresheaf "history $h_1$ occurs", with fibers $\{h_1\}$ at $e_{-1}, e_0, e_1$ and $\emptyset$ at
  $e_2$) matches the prose description at L2537–2538 and restores both the $e_{-1}$ and $e_2$
  evaluations verbatim.
- **Lean counterexample**: `Papers.arxiv_2410_13078.h1Literal_forall_eNeg1_eq_top` in
  `Papers/arxiv_2410_13078/ErrataCounterexamples.lean` formalizes `h1LiteralSubobject` matching the
  displayed diagram and proves $\phi_{e_{-1}}(h_2) = \top$ and $(\forall_H \phi)_{e_{-1}} = \top$.
- **Sharp amended statement**: `Papers.arxiv_2410_13078.simpleH1Sub`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_simpleH1_eNeg1`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_diamond_simpleH1_eNeg1`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_simpleH1_e2`,
  `Papers.arxiv_2410_13078.simpleWorld_forall_diamond_simpleH1_e2`, and
  `Papers.arxiv_2410_13078.example_invalidate_barcan_converse` in
  `Papers/arxiv_2410_13078/BarcanAndActualism.lean` define the subpresheaf
  `{h ∈ H_e | h.1 = simpleH1}` and prove both $(\forall_H \phi)_{e_{-1}} = \bot < \top =
  (\forall_H \Diamond \phi)_{e_{-1}}$ and the exact $e_2$ sieve separation, refuting
  $\forall x \Diamond \phi \supset \Diamond \forall x \phi$.

---

### 5. Totalized Scott Existence Predicate & Universal Quantification Over Implication (Section 4.3)

- **Source location**: `arXiv:2410.13078v1`, Section 4.3 (`main.tex` L2595–2603 and L2650–2662).
- **Source statements**:
  1. Defining $\mathsf{E}(t) \leftrightsquigarrow \exists y\,(t =_X y)$ (`main.tex` L2597), L2601–2603
     notes that $\Box \mathsf{E}(t) \ne \mathsf{E}(t)$ in general, and Example 4.16 (L2660–2662)
     applies Example 4.15 to $\phi := \mathsf{E}(x)$ to refute
     $\forall x \Diamond \mathsf{E}(x) \supset \forall x \mathsf{E}(x)$.
  2. Lines 2650–2657 state that $\forall x (\Diamond \mathsf{E}(x) \supset \mathsf{E}(x))$ equals
     $\forall x \Diamond \mathsf{E}(x) \supset \forall x \mathsf{E}(x)$ "since in any topos
     $\forall_X$ is an internal functor."
- **Note**:
  1. For total generalized elements in an elementary topos (and in particular in every presheaf
     topos, as computed in `main.tex` L2609–2616 itself), $\exists y\,(t =_X y)$ is identically equal
     to $\top_X$, so $\Box \mathsf{E} = \mathsf{E}$ and
     $\forall_X \Diamond \mathsf{E} \le \forall_X \mathsf{E}$ hold unconditionally; obtaining a
     nontrivial extent-of-existence predicate as in Scott (1979) requires an explicit partial/extent
     subpresheaf $E \hookrightarrow X$ (such as $H_1 \hookrightarrow H$ in Example 4.15).
  2. Monotonicity (internal functoriality) of $\forall_X$ yields only the lax inequality
     $\forall_X (\psi \Rightarrow \chi) \le (\forall_X \psi) \Rightarrow (\forall_X \chi)$, not
     equality in general.
- **Lean counterexamples**: In `Papers/arxiv_2410_13078/ErrataCounterexamples.lean`:
  - `Papers.arxiv_2410_13078.scottExistsPred_presheaf_eq_trueConst`,
    `Papers.arxiv_2410_13078.scottExistsPred_box_eq`, and
    `Papers.arxiv_2410_13078.scottExistsPred_forall_diamond_le_forall` prove that
    $\exists y\,(x =_X y) = \top_X$, $\Box \mathsf{E}_{\mathrm{eq}} = \mathsf{E}_{\mathrm{eq}}$, and
    $\forall_X \Diamond \mathsf{E}_{\mathrm{eq}} \le \forall_X \mathsf{E}_{\mathrm{eq}}$.
  - `Papers.arxiv_2410_13078.forall_imp_not_preserved_counterexample` takes $X = \mathrm{Fin}\,3$
    in `Type 0` with equivalence classes $\{0, 1\}$ and $\{2\}$ and $\phi = \{0\}$, proving
    $\forall_X (\Diamond \phi \Rightarrow \phi) = \bot \ne \top =
    (\forall_X \Diamond \phi) \Rightarrow (\forall_X \phi)$.
- **Sharp amended statements**: In `Papers/arxiv_2410_13078/BarcanAndActualism.lean`,
  `Papers.arxiv_2410_13078.actualistExistsPred_presheaf_eq_trueConst` formalizes the totalized
  identity-existence evaluation (`= trueConst`), `Papers.arxiv_2410_13078.forall_imp_le_imp_forall`
  proves the lax inequality $\forall_X (\psi \Rightarrow \chi) \le (\forall_X \psi) \Rightarrow
  (\forall_X \chi)$, and `Papers.arxiv_2410_13078.example_actualist_thesis_universal_fails` and
  `Papers.arxiv_2410_13078.example_actualist_thesis_conseq_fails` prove that for the partial
  existence predicate $E := \chi_{H_1}$ on `historiesPresheaf SimpleWorld`, both
  $\forall_H (\Diamond E \Rightarrow E)$ and $(\forall_H \Diamond E) \Rightarrow (\forall_H E)$
  fail to equal $\top$.

---

### 6. Unquotiented Internal Preorder Models (Definition 2.11) and Nonempty Histories (Definition 2.17)

- **Source locations**: `arXiv:2410.13078v1`, Section 2.3 Definition 2.11 (`main.tex` L672–686) and
  Section 2.4 Definition 2.17 & Example 2.19 (`main.tex` L784–795, L834, L847).
- **Source statements**:
  1. Definition 2.11 defines a categorical order model of `(IS4)` on a cartesian closed internal
     *preorder* with coproducts (not assuming antisymmetry), requiring $d(\top) = \top$ and
     $d(a \wedge b) = d(a) \wedge d(b)$ (up to preorder equivalence in a general unquotiented
     preorder).
  2. Definition 2.17 defines a history as a "proper maximal directed subset" of a causal poset
     $W$, while requiring every $H_e = \{h \in H \mid e \in h\}$ to be nonempty (`main.tex`
     L791); Example 2.19 also prints `e₁`/`h₁` typos in the $h_2$ / $H_{e_2}$ clauses
     (`main.tex` L834, L847).
- **Note**:
  1. While all power-object models (`PowerObject.leRelSubobject`) are antisymmetric internal Heyting
     algebras (`InternalHeytingAlgebra`, `Is4OrderAlgebra`), `(IS4)` soundness holds on arbitrary
     unquotiented internal Heyting preorders without antisymmetry, with $d$ preserving $\top$ and
     $\wedge$ up to preorder equivalence ($\top \le d(\top)$ and $d(a) \wedge d(b) \le d(a \wedge b)$).
  2. In any directed poset (such as `PUnit`, `ℕ`, or a single-history Minkowski spacetime), $W$
     itself is directed, so no proper subset of $W$ is maximal among directed subsets, and
     restricting maximality to proper subsets admits only $\emptyset$, violating $H_e \ne \emptyset$.
- **Lean witnesses**: In [`Papers/arxiv_2410_13078/ErrataCounterexamples.lean`](Papers/arxiv_2410_13078/ErrataCounterexamples.lean),
  `Papers.arxiv_2410_13078.boolIndiscreteIs4OrderPreorder` and
  `Papers.arxiv_2410_13078.boolIndiscrete_not_antisymm_and_d_top_ne` instantiate
  `Is4OrderPreorder (Type 0) Bool` with the indiscrete preorder $\top$ and prove that antisymmetry
  and strict $\top \gg d = \top$ fail while `(IS4)` soundness holds;
  `Papers.arxiv_2410_13078.no_proper_maximal_directed_on_punit` proves that on `PUnit` no proper
  subset is maximal directed and every proper subset is $\emptyset$.
- **Faithful definitions & theorems**: In [`Papers/arxiv_2410_13078/CategoricalModels.lean`](Papers/arxiv_2410_13078/CategoricalModels.lean),
  `InternalHeytingPreorder`, `Is4OrderPreorder`, `IsDistributiveOrderIs4Preorder`,
  `Is4OrderPreorder.sound`, `IsDistributiveOrderIs4Preorder.validates_C`,
  `Is4OrderAlgebra.toIs4OrderPreorder`, and `MaoCouple.toIs4OrderPreorder` formalize the general
  unquotiented preorder theory (with `alexandrovIs4OrderPreorder` and
  `alexandrovIs4OrderPreorder_sound` in [`Papers/arxiv_2410_13078/AlexandrovOperators.lean`](Papers/arxiv_2410_13078/AlexandrovOperators.lean)); in
  [`Papers/arxiv_2410_13078/HistoriesPresheaf.lean`](Papers/arxiv_2410_13078/HistoriesPresheaf.lean), `History` models histories as nonempty maximal directed subsets and `simpleH2` matches `H_{e_2} = \{h_2\}`.

## Source & Attribution

- **Title**: *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
- **Author(s)**: Michael J. Lambert
- **Copyright**: Copyright © 2024 Michael J. Lambert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13078 (`arXiv:2410.13078`, version `arXiv:2410.13078v1`, `2024-10-16`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 2, 3, and 4 of `arXiv:2410.13078v1` in full inside
  `namespace Papers.arxiv_2410_13078` (Section 5 *Prospectus* discusses open-ended future
  research directions and contains no mathematical definitions, lemmas, or theorems).
- **Formalization notes & Repairs**: Five localized mathematical discrepancies and two definition
  clarifications in `arXiv:2410.13078v1` are documented in `## Formalization Notes` with compiling
  genuine-carrier witnesses in [`ErrataCounterexamples.lean`](Papers/arxiv_2410_13078/ErrataCounterexamples.lean) and sharp
  definitions/theorems in the corresponding modules:
  1. Direct image membership in Lemma 2.4(2) holds as an inequality $\le$ in general and as an
     equality when $f$ is monic (`existsImage_memPred_le`, `existsImage_memPred_of_mono`).
  2. Transitivity of the "obviously undivided" relation in Lemma 3.24 additionally requires
     Belnap's Prior Choice Principle (`HasPriorChoice W`) alongside chain infima and density
     (`obviouslyUndivided_equivalence`).
  3. Presheaf Kripke–Joyal forcing of $\Box \phi$ in Proposition 4.1(1) quantifies over all
     incoming morphisms $f \colon D \to C$ (`presheaf_forces_alexandrovInt_iff`), while closure
     forcing in Proposition 4.1(2) holds at stage $C$ as stated (`presheaf_forces_alexandrovCl_iff`).
  4. In Example 4.15, defining the subpresheaf $H_1(e) = \{h \in H_e \mid h = h_1\}$ (rather than
     the displayed diagram with $\{h_1, h_2\}$ at $e_{-1}, e_0$) yields $(\forall_H \phi)_{e_{-1}}
     = \bot$ as well as the $e_2$ separation refuting $\forall x \Diamond \phi \supset
     \Diamond \forall x \phi$.
  5. In Section 4.3, totalized identity-existence $\exists y\,(x =_X y)$ equals $\top_X$ in every
     presheaf topos while $\forall_X$ satisfies only the lax inequality
     $\forall_X(\psi \Rightarrow \chi) \le (\forall_X \psi) \Rightarrow (\forall_X \chi)$; modeling
     extent-of-existence via $E := \chi_{H_1}$ in `SimpleWorld` refutes both forms of the actualist
     thesis.
  6. In Section 2.3–2.4, `InternalHeytingPreorder` / `Is4OrderPreorder` model Definition 2.11
     without assuming antisymmetry (`boolIndiscreteIs4OrderPreorder`), and `History` omits the
     contradictory word "proper" from Definition 2.17 so directed worlds admit nonempty maximal
     directed histories (`no_proper_maximal_directed_on_punit`).

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §2.1–2.3 | [`CategoricalModels.lean`](Papers/arxiv_2410_13078/CategoricalModels.lean) | Propositional modal syntax `ModalFormula`, Bierman–de Paiva Hilbert system `Is4Derivable`, classical `setAlexandrovInt` / `setAlexandrovCl`, `invImage_memPred`, `existsImage_memPred_le` / `existsImage_memPred_of_mono`, `InternalHeytingPreorder` & `InternalHeytingAlgebra` (`powerObjectInternalHeytingAlgebra`), `Is4OrderPreorder`, `Is4OrderAlgebra`, `IsDistributiveOrderIs4Preorder`, `IsDistributiveOrderIs4`, `MaoCouple`, soundness of `(IS4)`, `(C)`, and `(B)` |
| §2.4 | [`HistoriesPresheaf.lean`](Papers/arxiv_2410_13078/HistoriesPresheaf.lean) | Nonempty maximal directed histories `History W`, downward closure `History.lower_closed`, Zorn extension `History.exists_extension`, contravariant `historiesPresheaf W`, four-event branching poset `SimpleWorld` (`simpleH1`, `simpleH2`) |
| §3.1–3.3 | [`AlexandrovOperators.lean`](Papers/arxiv_2410_13078/AlexandrovOperators.lean) | Internal Alexandrov operators `alexandrovInt` and `alexandrovCl`, Kripke–Joyal forcing characterizations (`elementwise_le_iff`, `forces_memPred_alexandrovInt_iff`, `forces_memPred_alexandrovCl_iff`), comonad/monad/strength laws, `alexandrovIs4OrderAlgebra` & `alexandrovIs4OrderPreorder` (Theorem 3.18), `upsegment_eq_downsegment_of_symmetric`, `alexandrovCl_adj_alexandrovInt`, `alexandrovMaoCouple` (Theorem 3.21), classical `Type u` agreement |
| §3.4 | [`ObviouslyUndivided.lean`](Papers/arxiv_2410_13078/ObviouslyUndivided.lean) | `ObviouslyUndivided`, `SimpleWorld` choice-point analysis (Example 3.23), `HasChainInfima`, `HasPriorChoice`, `obviouslyUndivided_equivalence` (Lemma 3.24), `presheaf_isEquivRel_iff_pointwise` (Lemma 3.25), `historiesPresheafMaoCouple` and `simpleWorldMaoCouple` (Theorem 3.26) |
| §3.4 (witness) | [`DenseBranchingWorld.lean`](Papers/arxiv_2410_13078/DenseBranchingWorld.lean) | Continuous Y-branching spacetime over `ℝ` simultaneously instantiating `DenselyOrdered`, `HasChainInfima`, and `HasPriorChoice` with two distinct histories (`denseBranchingWorld_nontrivial_branching`, `denseBranchingWorldMaoCouple`) |
| §4.1–4.2 | [`PresheafComputations.lean`](Papers/arxiv_2410_13078/PresheafComputations.lean) | `presheaf_forces_alexandrovInt_iff` and `presheaf_forces_alexandrovCl_iff` (Proposition 4.1), pullback kernels (`kernelRel`), explicit sieve formulas for `eqPred`, `predTranspose`, `downsegment`, `upsegment`, `singleton`, and `alexandrovInt`, epistemic indistinguishability on `historiesPresheaf W` |
| §4.3 | [`BarcanAndActualism.lean`](Papers/arxiv_2410_13078/BarcanAndActualism.lean) | `alexandrovInt_terminal_eq_id` (Proposition 4.8), `alexandrovCl_terminal_eq_id` (Proposition 4.12), Barcan formulas (`barcan_forall_box`, `barcan_exists_box`, `barcan_diamond_forall`, `barcan_diamond_exists`, `barcan_exists_diamond_converse`), `ℕ` even-number counterexample (Example 4.11), `SimpleWorld` Barcan converse countermodel (Example 4.15), existence predicates, refutation of the actualist thesis (Example 4.16) |
| Formalization Notes | [`ErrataCounterexamples.lean`](Papers/arxiv_2410_13078/ErrataCounterexamples.lean) | Compiling genuine-carrier counterexamples and preorder/history witnesses for all six entries in `## Formalization Notes` |

## Canonical Shared Carriers Reused

The formalization states all definitions and theorems directly on shared upstream carriers from
`Mathlib` (`CategoryTheory.Subobject`, `CategoryTheory.Presheaf.classifier`, `CategoryTheory.Sieve`,
`PartialOrder`, `DenselyOrdered`, `DirectedOn`) and `PaperLib.CategoryTheory.Logic`
(`ElementaryTopos`, `ClassifierAlgebra`, `ToposExactness`, `InternalOrders`, `MikkelsenJoin`,
`KripkeJoyal`, `PresheafForcing`).
