# Conditional Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conditional algebras* by Sergio Celani, Rafał Gruszczyński, and Paula
Menchón (`arXiv:2404.13480`, 2025-02-27).

## Formalization Notes

Formalization notes for Sergio Celani, Rafał Gruszczyński, and Paula Menchón,
*Conditional algebras*, `arXiv:2404.13480` (2025-02-27, https://arxiv.org/abs/2404.13480).

### 1. Proposition 2.6 (`\label{prop:power-set-algebra}`, `main.tex` lines 498–504)

- **Compiled statement**: For a t-frame $\mathfrak{X} = \langle X, T \rangle$ and a family
  $\mathcal{F}_X$ of subsets of $X$, Proposition 2.6 states that $\langle \mathcal{F}_X,
  \rightarrowtriangle_T \rangle$ with
  $$U \rightarrowtriangle_T V \coloneqq \{x \in X : (\forall Z \in \mathcal{P}(U) \cap
  \mathcal{F}_X)\, T(x, Z) \subseteq V\}$$
  is a conditional algebra.
- **Formalization note**: An arbitrary family $\mathcal{F}_X \subseteq \mathcal{P}(X)$ need not be a
  Boolean subalgebra of $\mathcal{P}(X)$, and even when $\mathcal{F}_X$ is a Boolean subalgebra of
  $\mathcal{P}(X)$, $\mathcal{F}_X$ need not be closed under $\rightarrowtriangle_T$. On
  $X = \mathrm{Bool}$ with the two-element Boolean subalgebra $\mathcal{F}_X = \{\emptyset,
  \mathrm{Bool}\}$ and the t-frame relation
  $$T(x, Z, y) \iff (x = \mathrm{true} \land Z = \emptyset \land y = \mathrm{true}),$$
  one has $\emptyset, \emptyset \in \mathcal{F}_X$ while
  $\emptyset \rightarrowtriangle_T \emptyset = \{\mathrm{false}\} \notin \mathcal{F}_X$. In the
  sequel of the paper (beginning with Definition 2.7 on lines 514–516), $\rightarrowtriangle_T$ is
  evaluated either as an operation into $\mathcal{P}(X)$ (the full complex conditional algebra
  $\mathsf{Cm}(\mathfrak{X}) = \langle \mathcal{P}(X), \rightarrowtriangle_T \rangle$) or on a
  Boolean subalgebra of $\mathcal{P}(X)$ closed under $\rightarrowtriangle_T$ (such as the clopen
  algebra $\mathsf{Co}(\mathfrak{X})$ of a conditional space in Proposition 5.6, where condition
  `(T2)` supplies clopen closure).
- **Counterexample in Lean**:
  - `Papers.arxiv_2404_13480.TFrame.nonClosedSubalgFrame`
  - `Papers.arxiv_2404_13480.TFrame.not_mem_bot_tCondi_nonClosedSubalgRel`
  - `Papers.arxiv_2404_13480.TFrame.exists_booleanSubalgebra_tFrame_not_closed`
    (`Papers/arxiv_2404_13480/Basic.lean`)
- **Amended statements in Lean**:
  - Order and algebraic identities `(C1)`–`(C3)` for `TFrame.tCondi T F` on `Set X` for an arbitrary
    family `F : Set (Set X)`: `TFrame.tCondi_univ_right`, `TFrame.tCondi_inter`,
    `TFrame.union_tCondi_subset` (`Papers/arxiv_2404_13480/Basic.lean`).
  - Conditional algebra on a Boolean subalgebra `B : BooleanSubalgebra (Set X)` closed under
    `TFrame.tCondi T B`: `Papers.arxiv_2404_13480.TFrame.conditionalAlgebraOfClosed`.
  - Full complex conditional algebra on $\mathcal{P}(X)$:
    `Papers.arxiv_2404_13480.TFrame.ComplexAlgebra` (`ComplexAlgebra.instConditionalAlgebra`).

## Source & Attribution

- **Title**: *Conditional algebras*
- **Author(s)**: Sergio Celani, Rafał Gruszczyński, Paula Menchón
- **Copyright**: Copyright © 2025 Sergio Celani, Rafał Gruszczyński, Paula Menchón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13480 (`arXiv:2404.13480v3`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, theorem, corollary, and example across
Sections 1–9 of `main.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2404_13480` and exported through `Papers/arxiv_2404_13480.lean`.

- **Statement notes**: See `## Formalization Notes` for the closure hypothesis needed in
  Proposition 2.6 (`\label{prop:power-set-algebra}`, `main.tex:498–504`), accompanied by a
  finite Boolean-subalgebra counterexample (`TFrame.exists_booleanSubalgebra_tFrame_not_closed`)
  and the closed-subalgebra and full power-set formulations (`TFrame.conditionalAlgebraOfClosed`,
  `TFrame.ComplexAlgebra`).

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Basic.lean` | `ConditionalAlgebra`, monotonicity/antitonicity laws, consequent sets and filters $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F})$, `TFrame`, `tCondi`/`fullTCondi`, `conditionalAlgebraOfClosed`, `ComplexAlgebra`, non-closure counterexample, and upward closures `IsUpwardClosedIn`/`upwardClosure` | Sec. 1, Sec. 2 (2.1), Sec. 4 |
| `Morphisms.lean` | `ConditionalHomClass`, `ConditionalHom`, `ConditionalEquiv`, upward-closure complex isomorphism, and `ConditionalSubalgebra` | Sec. 4, Sec. 6, Sec. 7 |
| `Witnesses.lean` | Concrete models `TrivialCondAlgebra`, `NatPowCondAlgebra` ($\mathcal{P}(\mathbb{N})$), and `natAddTFrame` ($\langle \mathbb{N}, + \rangle$) | Sec. 2.2, Sec. 4, Sec. 5 |
| `StoneExtensions.lean` | Stone spectrum `StoneSpectrum A` (`TauCeti`/`PaperLib` Boolean Stone duality), `closedOfPFilter`, `pfilterOfSet`, `idealOfOpen`, clopen compactness separation, and distinct two-point witnesses on `Bool × Bool` | Sec. 1.1, Sec. 2 |
| `BooleanEquivalences.lean` | `BooleanEquivalence`, Koppelberg order isomorphism with `BooleanSubalgebra A`, closed-set lifting relation `RelLe` ($\preceq_E$), and filter-intersection characterization | Sec. 7 |
| `BooleanCongruences.lean` | `BooleanCon`, order isomorphism with `Order.Ideal A` and dual order isomorphism with `Closeds (StoneSpectrum A)`, $\theta(Y)$, and equalizer witness on `pfilterOfSet Y` | Sec. 8 |
| `UltrafilterFrame.lean` | Ultrafilter relation $T_A$ (`ultrafilterRel`), `ultrafilterFrame`, closedness of sections, multirelation $R_\rightarrowtriangle$ reduction, `Em A`, and Stone's representation embedding `stoneCondHom` | Sec. 2, Sec. 2.1 |
| `CanonicalExtension.lean` | Closed-open characterizations of $\rightarrowtriangle_{T_A}$, $\pi$-extension `condiPi`, dual relation $G_\rightarrowtriangle$ (`condiSigmaRel`), $\sigma$-extension `condiSigma` and `SigmaExtension`, $\sigma \le \pi$, and `IsSmooth` | Sec. 2.2 |
| `Smoothness.lean` | Smoothness of `TrivialCondAlgebra A` and non-smoothness of $\rightarrowtriangle$ in $\mathsf{CA}$ via `NatPowCondAlgebra` (`exists_condi_not_smooth`) | Sec. 2.2 |
| `MultiModalAntitone.lean` | `MultiModalAntitoneAlgebra` (built on `ModalAlgebra`), `(M3)` $\leftrightarrow$ `(M3*)`, `FullMultiModalAntitoneAlgebra`, definitional equivalence `conditionalAlgebraEquivFullMMA`, and `mmaRel` | Sec. 3 |
| `MultiModalExtension.lean` | Canonical extension `ComplexMMA` and `stoneEmbedding`, comparison of `[Q_a]` with `condiPi`, and proper non-full witness `BoolProdProperMMA` | Sec. 3 |
| `TFrameRepresentation.lean` | Failure of naive embedding on `natAddTFrame`, $T'_A$ (`ConditionalAlgebra.ultrafilterPrimeRel`) equivalence with $T_A$ on closed middle sets, and upward-closure t-frame representation via `TFrame.ComplexAlgebra.principalUltrafilter` into `TFrame.upwardClosure` of `ultrafilterPrimeRel` (`TFrame.ComplexAlgebra.upwardClosure_ultrafilterPrimeRel_iff`, `TFrame.ComplexAlgebra.rel_imp_upwardClosure_ultrafilterPrimeRel`) | Sec. 4 |
| `TopologicalDuality.lean` | `ConditionalSpace`, upward closure of $T$ on closed sets, expanded Stone space $\mathsf{Es}(\mathfrak{A})$, clopen conditional algebra $\mathsf{Co}(\mathfrak{X})$, `stoneClopensEquiv`, `ConditionalSpaceEquiv`, and `evalEquiv` | Sec. 5 |
| `CategoricalDuality.lean` | Relational characterization of conditional homomorphisms, `ConditionalFunc`, clopen-preimage characterization, `CondAlgCat`, `CondSpaceCat`, and categorical duality `dualityEquivalence` | Sec. 6 |
| `Subalgebras.lean` | C-equivalences (`IsCEquivalence`, `CEquivalence`) and characterization of conditional subalgebras (`isCEquivalence_stoneRel_iff`) | Sec. 7 |
| `SubalgebraDuality.lean` | Dual lattice isomorphism `subalgebraOrderIsoCEquivalence` between `ConditionalSubalgebra A` and `CEquivalence (StoneSpectrum A)` and separating `ConstCondAlgebra` witness | Sec. 7 |
| `Congruences.lean` | `ConditionalCon`, quotient conditional algebras `ConditionalCon.Quotient`, closed middle sets $\mathbf{C}(x, y)$ (`closedMidSet`) with Kuratowski–Zorn minimal elements, and $T$-closed sets (`IsTClosed`, `TClosed`) | Sec. 8 |
| `CongruenceDuality.lean` | Congruence characterization `isConditionalCon_booleanConOfClosed_iff`, dual lattice isomorphism `congruenceOrderIsoTClosed`, and separating witnesses | Sec. 8 |
| `Subvarieties.lean` | Equational subvarieties $\mathsf{PSB}$ (`IsPseudoSubordinationAlgebra`), $\mathsf{PsC}$ (`IsPseudoContactAlgebra`), $\mathsf{SIA}$ (`IsStrictImplicationAlgebra`), and $\mathsf{S^2IA}$ (`IsSymmStrictImplicationAlgebra`), `(C3*) + (C6)` $\Rightarrow$ `(C8)`, $\mathsf{S^2IA} = \mathsf{SIA} \cap \mathsf{PsC}$, and finite separating algebras for the subvariety poset | Sec. 9 |
| `SubvarietyCorrespondences.lean` | Dual spaces of pseudo-subordination algebras (`isPseudoSubordinationAlgebra_iff_ultrafilterRel_singleton`), subordination relation $S$ recovery, left/right Zorn filter extensions, and expanded-Stone-space correspondences `(A4)`–`(A8)` | Sec. 9.1, Sec. 9.2 |
| `Canonicity.lean` | Syntactic conditional equations (`CondTerm`, `CondEquation`, `CondEquation.IsPiCanonical`), closed-section lemma, conditional-space complex-algebra equivalences `(T1*)`, `(T3*)`, `(T4)`–`(T8)`, $\pi$-canonicity of `(C1*)`, `(C3*)`, `(C4)`–`(C8)`, and closure of $\mathsf{PSB}$, $\mathsf{PsC}$, $\mathsf{SIA}$, and $\mathsf{S^2IA}$ under `ConditionalAlgebra.Em` | Sec. 9.3 |
