# Coarsening and Parallelism with Reduction Multigrids for Hyperbolic Boltzmann Transport

Lean 4 formalization of the mathematical constructions, reduction multigrid identities, Krylov and
fixed-sparsity polynomial approximations, two-pass parallel CF-splitting algorithms, and multilevel
complexity and parallel repartitioning properties from S. Dargaville, R. P. Smedley-Stevenson,
P. N. Smith, and C. C. Pain, *Coarsening and parallelism with reduction multigrids for hyperbolic
Boltzmann transport* (`arXiv:2408.08262`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing S. Dargaville,
R. P. Smedley-Stevenson, P. N. Smith, and C. C. Pain, *Coarsening and parallelism with reduction
multigrids for hyperbolic Boltzmann transport* (`arXiv:2408.08262`,
`https://arxiv.org/abs/2408.08262`).

### 1. Algorithm 1 (`PMISR`, Section 4, lines 328–329): Loop Termination Guard and Unassigned-Neighbor Quantifier

#### Source Location
`paper.tex`, Section 4, Algorithm 1
(, *Parallel Modified Independent Set for Reduction multigrids - PMISR*),
lines 328–329:

```latex
\State $n_\textrm{loops} = 1$
\While{$n_\textrm{loops} > n_\textrm{loops}^\textrm{max}$ or there are nodes not in $F$ or $C$}
\State $D = \{i: w_i < w_j, \forall j \in S_i \cup S_i^\textrm{T}\}$
```

#### Discrepancies

1. **Inverted loop continuation inequality (line 328)**:
   Line 328 writes the `while` continuation condition as
   $n_{\textrm{loops}} > n_{\textrm{loops}}^{\max}$ **or** there are nodes not in $F$ or $C$,
   with $n_{\textrm{loops}}$ initialized to $1$ on line 327. Once $n_{\textrm{loops}} >
   n_{\textrm{loops}}^{\max}$ holds (either immediately upon entry when
   $n_{\textrm{loops}}^{\max} = 0$, or once $n_{\textrm{loops}}$ reaches
   $n_{\textrm{loops}}^{\max} + 1$), the disjunction remains `True` on every subsequent iteration
   because $n_{\textrm{loops}}$ strictly increases, even after every vertex has been assigned
   ($V \setminus (F \cup C) = \emptyset$). Thus the loop literally stated on line 328 fails to
   terminate. Replacing the guard with the conjunction
   $n_{\textrm{loops}} \le n_{\textrm{loops}}^{\max}$ **and** there are nodes not in $F$ or $C$
   (matching the prose in Section 5.2, line 488, which specifies a maximum number of iterations
   $n_{\textrm{loops}}^{\max}$) restores finite termination.

2. **Unrestricted neighbor quantifier in candidate selection (line 329)**:
   Line 329 defines the candidate set $D = \{i : w_i < w_j,\; \forall j \in S_i \cup S_i^{\textrm{T}}\}$
   without restricting $i$ and $j$ to the currently unassigned vertex set $U = V \setminus (F \cup C)$.
   When an unassigned vertex $i \in U$ has a symmetrized strong neighbor $j \in S_i \cup S_i^{\textrm{T}}$
   that was already assigned to $C$ in an earlier round and satisfies $w_j < w_i$, the literal
   condition $\forall j \in S_i \cup S_i^{\textrm{T}}, w_i < w_j$ prevents $i$ from ever entering $D$
   in later iterations, even when all neighbors of $i$ are already in $C$. Consequently, $D$ can
   become empty while unassigned vertices remain that have no neighbors in $F$, producing a
   non-maximal independent set $F$ even when $n_{\textrm{loops}}^{\max} \ge |V|$ and all vertex
   weights $w_i = |S_i| + |S_i^{\textrm{T}}| + r_i$ ($r_i \in (0, 1)$) are pairwise distinct.
   Restricting candidate selection to unassigned vertices and unassigned neighbors,
   $$D = \{i \in U : \forall j \in (S_i \cup S_i^{\textrm{T}}) \cap U,\; w_i < w_j\},$$
   in accordance with Luby-type parallel independent-set coarsening, ensures $D \neq \emptyset$
   whenever $U \neq \emptyset$ and guarantees that $F$ is a maximal independent set in the
   symmetrized strength-of-connection graph after at most $|V|$ iterations.

#### Lean Verification
Both discrepancies and their repaired counterparts are formalized in
`Papers/arxiv_2408_08262/CFSplitting.lean` inside `namespace Papers.arxiv_2408_08262`:

- **Non-terminating literal loop guard**: `pmisrLiteralLoopGuard_nonterminating` proves that
  under `pmisrLiteralLoopGuard maxLoops nLoops U := nLoops > maxLoops ∨ U.Nonempty`, whenever
  `nLoops > maxLoops` (in particular for `maxLoops = 0` at `nLoops = 1`, or after `maxLoops + 1`
  steps), `pmisrLiteralLoopGuard maxLoops (nLoops + k) ∅` holds for all `k : ℕ`.
- **Non-maximal literal candidate counterexample**: `pmisrLiteral_not_maximal_witness` constructs an
  explicit $6 \times 6$ real matrix `A` with strength threshold $\alpha = 1/2$ and random
  offsets $r : \mathrm{Fin}\,6 \to \mathbb{R}$ satisfying $0 < r_i < 1$ such that the edge-distinct
  weights $w_i = |S_i| + |S_i^{\textrm{T}}| + r_i$ cause the literal rule `pmisrLiteral` to
  stabilize on $\{0, 4, 5\}$ (which is not maximal since vertex `2` has no neighbors in
  $\{0, 4, 5\}$), whereas the repaired `pmisr` algorithm produces the maximal independent set
  $\{0, 2, 4, 5\}$.
- **Amended theorems**: `pmisr_isPartition` and `pmisr_isIndepSet` establish that `pmisr`
  produces a valid CF partition satisfying heuristic **H1R** for any iteration cap `maxLoops`, and
  `pmisr_maximal_of_edge_distinct_matrix` proves inclusion-maximality of $F$ after $|V|$ steps
  whenever weights are distinct across strong connections.

## Source & Attribution

- **Title**: *Coarsening and parallelism with reduction multigrids for hyperbolic Boltzmann transport*
- **Author(s)**: S. Dargaville, R. P. Smedley-Stevenson, P. N. Smith, C. C. Pain
- **Copyright**: UK Ministry of Defence © Crown owned copyright 2024/AWE (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08262 (`arXiv:2408.08262`); arXiv `math.NA` (2024-08-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization is verified in Lean 4 (`v4.36.0`) with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) and places all paper-specific definitions, structures, lemmas,
theorems, and local instances inside `namespace Papers.arxiv_2408_08262`.

### Scope
- **Formalized**:
  - **Section 2 (`Discretisation`)**: The continuous first-order time-independent Boltzmann Transport
    Equation (`eq:bte`) via Fréchet derivatives and Bochner integrals, $\mathbb{R}$-linearity and the
    streaming limit ($\Sigma_{\textrm{t}} = \Sigma_{\textrm{s}} = 0$), the $2 \times 2$ Continuous/Discontinuous
    Galerkin Sub-Grid Scale (SGS) block system (`eq:SGS_full`), equivalence with the three-step
    Schur-complement elimination procedure, angular block-diagonal decoupling under uniform angular
    discretisations, and an explicit 1D stabilized CG/DG advection-reaction witness proving
    asymmetry, non-normality, and permutation-invariant non-triangularity of $\mat{A} - \mat{B}\hat{\mat{D}}^{-1}\mat{C}$.
  - **Section 3 & 3.1 (`Reduction multigrid` & `AIRG`)**: Coarse/fine (CF) block splitting (`eq:air_two`),
    ideal and approximate prolongation/restriction operators (`eq:prolong`) including the classical
    one-point prolongator, Petrov–Galerkin Schur-complement coarse-grid invariance for arbitrary
    prolongation weights, exact one-cycle two-grid error annihilation with post-F-point smoothing,
    approximate two-grid error block decomposition, GMRES matrix polynomials (`eq:gmres_poly`) with
    exact tall-skinny QR least-squares residual equivalence and Elman geometric contraction bounds,
    and fixed-sparsity matrix power polynomials (`eq:fixed_sparsity`) with distance-2 restrictor
    locality, 1-ring halo row independence (including sharpness at degree 3 for post-dropped exact
    powers versus arbitrary-degree locality for step-by-step masked powers), and diagonal invariance.
  - **Section 4 (`CF splitting`)**: Strength-of-connection sets $S_i$ and strong influences
    $S_i^{\textrm{T}}$ (`eq:soc`), symmetrized SoC graph, heuristics **H1R** and **H2R**, the
    two-pass **PMISR** (`alg:pmisr`) and **DDC** (`alg:cleanup`) algorithms, unconditional CF
    partitioning and **H1R** preservation, inclusion-maximality under edge-distinct weights,
    separation against PMIS "swap", monotonic reduction of row-wise diagonal dominance ratios $\theta_i$,
    unconditional **H2R** satisfaction, strict row diagonal dominance and invertibility (`IsUnit`) of
    $\mat{A}_{\textrm{ff}}$ via Levy–Desplanques and Varah's $\ell_\infty$ bound for $\alpha_{\textrm{diag}} < 1$,
    invariance on diagonal blocks ($\alpha = 0$), uniform histogram binning threshold bounds, and
    formal counterexamples documenting two literal pseudocode discrepancies in Algorithm 1 (see
    `## Formalization Notes`).
  - **Section 5 (`Results`)**: Multilevel grid complexity, operator complexity, and storage
    complexity (`eq:mat_store`), single-iteration coarse-solve storage reduction, characteristic
    semi-coarsening ($\rho = 1/2$) grid complexity bound ($< 2$), storage-versus-operator complexity
    separation under slow coarsening, MPI rank partitioning (`localNnz`, `nonlocalNnz`, nonzero
    conservation), interlaced rank-halving per-node load balance and nonlocal nonzero monotonicity,
    work-unit / grind-time / strong & weak scaling efficiency identities, and an end-to-end concrete
    SGS + PMISR-DDC + AIRG reduction multigrid hierarchy instantiation.
- **Not formalized**: Empirical supercomputer wall-clock timing runs and experimental plots from
  ARCHER2 reported in Figure 1 (Section 4) and Tables 1–9 and Figures 2–7 (Section 5).

## Module Map

- `Papers/arxiv_2408_08262.lean`: Root umbrella module re-exporting all formalization submodules.
- `Papers/arxiv_2408_08262/BoltzmannDiscretisation.lean`: Continuous BTE, SGS block system, three-step
  Schur elimination, angular block-diagonality, and non-triangular advection witness (Section 2).
- `Papers/arxiv_2408_08262/ReductionMultigrid.lean`: CF block operators, ideal/approximate reduction
  multigrid, GMRES QR least-squares polynomials, and fixed-sparsity power locality (Section 3).
- `Papers/arxiv_2408_08262/CFSplitting.lean`: Strength of connection, H1R/H2R heuristics, PMISR,
  DDC, diagonal dominance invertibility, histogram binning, and Algorithm 1 counterexamples (Section 4).
- `Papers/arxiv_2408_08262/ComplexityAndScaling.lean`: Multigrid complexity metrics, characteristic
  semi-coarsening bounds, interlaced MPI rank halving, scaling efficiency identities, and end-to-end
  SGS + PMISR-DDC + AIRG witness (Section 5).
- `## Formalization Notes`: Formalization notes and counterexamples for Algorithm 1.
