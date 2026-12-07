# On Profinite Quandles (`arXiv:2406.15387v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement and proof-step discrepancies identified while formalizing
Byard, Cai, Jones, Vuong, and Yetter, *On Profinite Quandles* (`arXiv:2406.15387v2`,
`main.tex`), together with the corresponding Lean 4 counterexamples
and amended theorems proved under standard Lean axioms in `namespace Papers.arxiv_2406_15387`.

### 1. Core Quandle Formula in Section 2 (`main.tex`, lines 556–558)

- **Source statement (`arXiv:2406.15387v2`, Section 2, Example "Core quandle", lines 556–558)**:
  For an arbitrary group $G$, the core quandle operation is written as
  $(x, y) \mapsto x y^{-1} x$ rather than $(x, y) \mapsto y x^{-1} y$.
- **Mathematical note**:
  In an additive abelian group $(A, +)$, $(x, y) \mapsto x - y + x = 2x - y$ transposes the roles
  of $x$ and $y$ relative to Takasaki's $(x, y) \mapsto y - x + y = 2y - x$.
  For general groups, the binary operation $\mathrm{paperCoreOp}(x, y) = x y^{-1} x$ is neither
  right-invertible nor involutory: at $y = 1$, $x \mapsto x^2$ fails to be bijective on
  $\mathfrak{S}_3$ and $\mathbb{Z}/2\mathbb{Z}$, and $(x \triangleleft 1) \triangleleft 1 = x^4 \neq x$
  on $\mathbb{Z}/5\mathbb{Z}$.
- **Formalized counterexamples and amended form (`Basic.lean`)**:
  - Counterexamples: `not_bijective_paperCoreOp_perm_fin3`, `not_bijective_paperCoreOp_zmod2`,
    `not_involutory_paperCoreOp_zmod5`.
  - Standard core quandle: `Quandle.Core G` (`rAct_core`), where `rAct x y = ofVal (y.val * x.val⁻¹ * y.val)`
    forms an involutory quandle and restricts on additive abelian groups to `Quandle.AddCore` (`coreAddEquivAddCore`).

### 2. Boundary Index $n = 2$ and Transposition Parity in Counterexample 4.3 (`main.tex`, lines 1159, 1163, 1176)

- **Source statement (`arXiv:2406.15387v2`, Section 4, Counterexample 4.3, lines 1156–1179)**:
  1. Line 1159 defines $M_n \subseteq \mathrm{Conj}(\mathfrak{S}_n)$ as the subquandle of $2$-cycles
     for $n \ge 2$ and states $\mathrm{Inn}(M_n) \cong \mathfrak{S}_n$, with each symmetry $S_{q_i}$
     of order $2$ (line 1163).
  2. Line 1176 states that for $\ell_n = (1\,2\,\dots\,2\lfloor n/2 \rfloor)$, the coordinates can
     be expressed as a product of $2\lfloor n/2 \rfloor$ transpositions.
- **Mathematical note**:
  1. At $n = 2$, $M_2 = \{(0\,1)\}$ is a singleton quandle, so $S_{(0\,1)} = \mathrm{id}_{M_2}$ has
     order $1$ and $|\mathrm{Inn}(M_2)| = 1 \neq 2 = |\mathfrak{S}_2|$. For all $n \ge 3$,
     $\mathrm{Inn}(M_n) \cong \mathfrak{S}_n$ holds, and in the infinite product
     $Q = \prod_{n=2}^\infty M_n$ every symmetry $S_q$ still has order $2$ because its $n = 3$
     coordinate has order $2$.
  2. For $n \ge 2$, the cycle $\ell_n$ of even length $2\lfloor n/2 \rfloor \ge 2$ has sign $-1$ and
     therefore requires an odd number ($2\lfloor n/2 \rfloor - 1$, rather than $2\lfloor n/2 \rfloor$)
     of transpositions. Because $2\lfloor n/2 \rfloor - 1$ is odd for every $n \ge 2$, padding
     shorter words by pairs of equal transpositions brings all coordinates $2 \le n \le N$ to a
     common odd word length, so $\ell$ still belongs to
     $\widehat{\mathrm{Inn}}_D(Q) \setminus \Psi(\mathrm{Inn}(Q))$ and the counterexample's main
     conclusion holds unchanged.
- **Formalized counterexamples and amended statements (`NonprofiniteInn.lean`)**:
  - Boundary and parity disproofs: `subsingleton_twoCycleQuandle_two`,
    `not_nonempty_rightInn_twoCycle_two_mulEquiv_perm`, `sign_evenPrefixCycle`,
    `not_exists_even_swap_list_evenPrefixCycle`.
  - Amended statements and main conclusion: `rightInnTwoCycleEquivPerm` (for $n \ge 3$),
    `orderOf_symmInn_twoCycleProdQuandle`, `ellDiagram_notMem_range_rightInnToDiagram`,
    `not_isProfiniteGroup_range_rightInnToDiagram_twoCyclePrefix`,
    `not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd`.

### 3. Faithfulness of the $\widehat{\mathrm{Inn}(Q)}$-Action in Section 5 (`main.tex`, lines 1258–1268)

- **Source statement (`arXiv:2406.15387v2`, Section 5, lines 1258–1268)**:
  For an algebraically connected profinite quandle $Q$ with stabilizer
  $H = \mathrm{Stab}_{\widehat{\mathrm{Inn}(Q)}}(q)$, line 1258 defines $|Hg_\delta| = g \in
  \widehat{\mathrm{Inn}(Q)}$ via $x \cdot g = x \triangleleft Hg_\delta$ for all $x \in Q$, and the
  first theorem of Section 5 (lines 1260–1262) concludes $|Hh| \in Z(H)$ and
  $|Hg_\delta| = g_\delta^{-1}|Hh|g_\delta$ by invoking $|Hg_\delta g| = g^{-1}|Hg_\delta|g$ (line
  1267).
- **Mathematical note**:
  While $x \cdot (g^{-1}|y|g) = x \triangleleft (y \cdot g) = x \cdot |y \cdot g|$ holds for all
  $x \in Q$, concluding $g^{-1}|y|g = |y \cdot g|$ inside $\widehat{\mathrm{Inn}(Q)}$ requires the
  action homomorphism $\widehat{\mathrm{Inn}(Q)} \to \mathrm{Aut}(Q)$ to be injective (faithful).
  Because $\widehat{\mathrm{Inn}(Q)}$ is the profinite completion of the *abstract* group
  $\mathrm{Inn}(Q)$, non-open finite-index normal subgroups of $\mathrm{Inn}(Q)$ can produce
  nontrivial elements in the action kernel inside $H$ that fail to commute with $|Hh|$. Specifically,
  on the infinite algebraically connected profinite quandle
  $Q = \prod_{n \in \mathbb{N}} \mathrm{Tak}(\mathbb{Z}/3\mathbb{Z})$, a discontinuous
  $\mathbb{F}_3$-linear functional on $(\mathbb{Z}/3\mathbb{Z})^{\mathbb{N}}$ vanishing on finitely
  supported sequences exhibits an element $k \in H$ acting as the identity on all of $Q$ that does
  not commute with any $s \in \widehat{\mathrm{Inn}(Q)}$ acting as $x \mapsto x \triangleleft 0$.
- **Formalized counterexamples and sharp amended theorems (`TakasakiCoset.lean`, `Connected.lean`)**:
  - Counterexample on $\prod_{n \in \mathbb{N}} \mathrm{Tak}(\mathbb{Z}/3\mathbb{Z})$:
    `isProfinitelyConnected_takasakiProdThree`, `exists_nontrivial_act_id_noncomm_takasakiProdThree`,
    `not_injective_profiniteInnToRightAut_takasakiProdThree`,
    `not_isCentralInSubgroup_profiniteSymmInn_takasakiProdThree`.
  - Unconditional symmetry topological generation of $\widehat{\mathrm{Inn}(Q)}$:
    `topologicallyGenerates_profiniteSymmInn_of_isProfinitelyConnected`.
  - Repaired characterization under faithful $\widehat{\mathrm{Inn}(Q)}$-action (instantiated on the
    infinite profinite quandle $\mathrm{Tak}(\mathbb{Z}_3)$ via
    `injective_profiniteInnToRightAut_addCore_padicThree` and `padicThreeConnected_characterization`):
    `profiniteConnected_characterization_of_injective`, `profiniteRightCosetTopQuandleEquiv`.
  - Unconditional characterization on the faithful effective quotient
    $\widehat{\mathrm{Inn}(Q)} / \ker(\text{action}) \cong \widehat{\mathrm{Inn}}_D(Q)$:
    `profiniteInnEffectiveQuotientEquivDiagram`, `diagramConnected_characterization`,
    `diagramRightCosetTopQuandleEquiv`.

### 4. Closedness of $H \le G$ in Profinite Right Coset Quandles (`main.tex`, lines 1318–1349)

- **Source statement (`arXiv:2406.15387v2`, Section 5, lines 1318–1320)**:
  For a profinite group $G$, a subgroup $H < G$, $h \in Z(H)$, and coset representatives
  $\{g_\delta\}_{\delta \in \Delta}$ of $H$ such that $\{g_\delta^{-1}hg_\delta\}_{\delta \in \Delta}$
  topologically generates $G$, $Q_{G,H,h}$ is stated to be an algebraically connected profinite
  quandle.
- **Mathematical note**:
  Line 1340 of the proof deduces $q_1 = q_2$ in $Q_{G,H,h} = H \backslash G$ from
  $\forall \lambda,\ \hat\pi_\lambda(q_1) = \hat\pi_\lambda(q_2)$, which holds if and only if
  $\bigcap_\lambda H N_\lambda = H$, i.e., if and only if $H$ is **closed** in $G$. Indeed, in any
  topological group $G$, $H \backslash G$ is Hausdorff if and only if $H$ is closed in $G$. Taking
  the profinite group $G = \mathrm{Multiplicative}\,\mathbb{Z}_2$, its proper dense subgroup
  $H = \langle 1 \rangle \cong \mathbb{Z} < G$, and $h = 1 \in Z(H)$, all hypotheses of lines
  1318–1320 hold, yet $Q_{G,H,h}$ is neither Hausdorff nor profinite under the quotient topology,
  and as an abstract quandle it is a nontrivial trivial quandle admitting no profinitely connected
  profinite topology.
- **Formalized counterexamples and sharp amended theorem (`TakasakiCoset.lean`, `Connected.lean`)**:
  - Counterexample on $(G = \mathrm{Multiplicative}\,\mathbb{Z}_2, H = \mathbb{Z}, h = 1)$:
    `padicTwoIntSubgroup_ne_top`, `topologicallyGenerates_padicTwoCosetConj`,
    `not_t2Space_padicTwoCosetQuandle`, `not_isProfiniteQuandle_padicTwoCosetQuandle`,
    `not_exists_profiniteTopology_isProfinitelyConnected_padicTwoCosetQuandle`.
  - Sharp equivalence and amended theorem with `IsClosed (H : Set G)` (instantiated on
    $\widehat{\mathrm{Inn}(\mathrm{Tak}(\mathbb{Z}_3))}$ via
    `padicThreeRightCoset_isProfiniteAndConnected`):
    `RightCosetQuandle.isClosed_iff_t2Space`, `RightCosetQuandle.isProfiniteQuandle_iff_isClosed`,
    `RightCosetQuandle.isProfinitelyConnected_of_topologicallyGenerates`.

## Source & Attribution

- **Title**: *On Profinite Quandles*
- **Author(s)**: Alexander W. Byard, Brian Cai, Nathan P. Jones, Lucy H. Vuong, David N. Yetter
- **Copyright**: Copyright © 2024 Alexander W. Byard, Brian Cai, Nathan P. Jones, Lucy H. Vuong, David N. Yetter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15387 (`arXiv:2406.15387v2`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, examples, counterexamples, propositions,
lemmas, and theorems of Byard, Cai, Jones, Vuong, and Yetter, *On Profinite Quandles*
(`arXiv:2406.15387v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero imported megatheorems and zero open-conjecture hypotheses.

All declarations reside inside `namespace Papers.arxiv_2406_15387` and are exported through the
umbrella module `Papers/arxiv-2406.15387.lean`. Where compiled statements in `arXiv:2406.15387v2`
require minor algebraic or topological refinements (detailed in `## Formalization Notes`), both concrete
counterexamples to the unrefined statements and sharp amended theorems are proved under standard
Lean axioms.

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Formalized Results |
|:--- |:--- |:--- |
| Section 2: Basic Quandle Theory | `Basic.lean` | Right-action quandle interface (`rAct`, `rInvAct`, `rackOfRightBijective`, `quandleOfRightOps`), Tait quandle (`TaitQuandle`, `taitEquivDihedralThree`), trivial quandle (`Shelf.Trivial`), right conjugation quandle (`RightConj`) and left adjoint (`Adconj`, `adconjHomEquiv`), involutory quandles (`Rack.IsInvolutory`), Takasaki quandles (`Quandle.AddCore`) and left adjoint (`AdTak`, `adTakHomEquiv`), core quandles (`Quandle.Core` and counterexamples on `paperCoreOp`), subquandle intersections and generated subquandles, `RightAut` and `RightInn` with normality (`RightInn.instNormal`), algebraic connectedness (`IsAlgConnected`) and finite coset characterization (`card_dvd_card_rightInn`, `closure_symmInn_union_reps_eq_top`, `rightCosetQuandleEquivConnected`, `RightCosetQuandle.isAlgConnected_of_generators`), products, disjoint unions (`DisjointUnion`), and augmented quandles with Joyce's universal augmentation theorem (`existsUnique_adconj_augmentation_hom`) |
| Section 3.1 & 3.2: Inverse Systems & Topological Properties | `InverseSystem.lean`, `Examples.lean` | Directed posets (`IsDirectedPoset`), quandle and group inverse systems and limits (`QuandleInverseSystem`, `GroupInverseSystem`, `AddGroupInverseSystem`), Stone topology and slim basis (`QuandleInverseSystem.isTopologicalBasis_slimBasis`), profinite quandles (`IsProfiniteQuandle`), finite and residually finite quandles (`QuandleProfiniteCompletion`), surjective image reduction and Kurosh–Bourbaki projection surjectivity (`QuandleInverseSystem.surjective_proj`), equivalence with compact totally disconnected topological groups (`isProfiniteGroup_iff`), profinite `Conj(G)` and `Tak(A)`, $p$-adic integers $\mathbb{Z}_p$, profinite integers $\widehat{\mathbb{Z}}$, absolute Galois groups $\mathrm{Gal}(K_{\mathrm{sep}}/K)$ (with perfect/imperfect field characterizations), locally finite rooted tree automorphism groups (`SimpleGraph.RootedTreeAut`), and Ariel Davis's non-profinite Stone topological quandle $\mathcal{Z} = \mathbb{Z}_* \sqcup \{s\}$ (`DavisQuandle`, `not_isProfiniteQuandle_davisQuandle`) |
| Section 3.3, 3.4 & Section 6: Products, Disjoint Unions, Subquandles & Cantor Quandle | `Constructions.lean` | Binary products (`instIsProfiniteQuandleProd`), disjoint unions (`DisjointUnion.instIsTopologicalQuandle`, `DisjointUnion.instIsProfiniteQuandle`), and arbitrary indexed products (`PiSystemIndex`, `instIsProfiniteQuandlePi`) of profinite quandles; slim-basis characterization of dense subquandles (`QuandleInverseSystem.dense_subquandle_iff_surjective_proj`); profiniteness iff closedness for subquandles (`isProfiniteQuandle_subquandle_iff_isClosed`) and subgroups (`isProfiniteGroup_subgroup_iff_isClosed`); topological closure of subquandles (`subquandleTopologicalClosure`); and the Cantor quandle (`CantorQuandle`) with non-complementation of closed subquandles (`not_complementedLattice_closedSubquandle_cantorQuandle`) |
| Section 4: Profinite Analogs of $\mathrm{Inn}(Q)$ | `ProfiniteInn.lean`, `NonprofiniteInn.lean` | Functoriality of `RightInn` along surjective rack homomorphisms, diagram-dependent profinite inner automorphism group $\widehat{\mathrm{Inn}}_D(Q)$ (`ProfiniteInnDiagram`), injective dense-range homomorphism $\mathrm{Inn}(Q) \to \widehat{\mathrm{Inn}}_D(Q)$ (`injective_rightInnToDiagram`, `denseRange_rightInnToDiagram`), Counterexample 4.3 on $Q = \prod_{n=2}^\infty M_n$ (`TwoCycleProdQuandle`, `ellDiagram_notMem_range_rightInnToDiagram`, `not_isProfiniteGroup_range_rightInnToDiagram_twoCyclePrefix`, `not_exists_isProfiniteGroup_mulEquiv_rightInn_twoCycleProd`), continuous actions of $\widehat{\mathrm{Inn}}_D(Q)$ and $\widehat{\mathrm{Inn}(Q)}$ (`ProfiniteInn`, `continuous_rDiagramInnSmul`, `continuous_rProfiniteInnSmul`, `existsUnique_continuous_profiniteInn_action`), and compact orbit-union profinite subquandles $Q_C$ (`isProfiniteQuandle_profiniteInnOrbitSubquandle`) |
| Section 5: (Profinitely) Algebraically Connected Profinite Quandles | `Connected.lean`, `TakasakiCoset.lean`, `Basic.lean`, `ProfiniteInn.lean` | Profinite algebraic connectedness (`IsProfinitelyConnected`) and topological generation (`TopologicallyGenerates`), right coset quandles $Q_{G,H,h}$ (`RightCosetQuandle`) and surjective functoriality (`RightCosetQuandle.surjective_map`), closed profinite stabilizers and equivariant right-coset homeomorphisms (`profiniteRightCosetHomeomorphConnected`), unconditional symmetry topological generation (`topologicallyGenerates_profiniteSymmInn_of_isProfinitelyConnected`), faithful-action and unconditional diagram/effective-quotient coset characterizations (`profiniteConnected_characterization_of_injective`, `profiniteRightCosetTopQuandleEquiv`, `profiniteInnEffectiveQuotientEquivDiagram`, `diagramConnected_characterization`), closed-subgroup profiniteness equivalence and topological-generation connectedness for $Q_{G,H,h}$ (`RightCosetQuandle.isProfiniteQuandle_iff_isClosed`, `RightCosetQuandle.isProfinitelyConnected_of_topologicallyGenerates`), end-to-end instantiation on $\mathrm{Tak}(\mathbb{Z}_3)$, and sharpness counterexamples on $\prod_{n \in \mathbb{N}} \mathrm{Tak}(\mathbb{Z}/3\mathbb{Z})$ and $\mathrm{Multiplicative}\,\mathbb{Z}_2$ |
