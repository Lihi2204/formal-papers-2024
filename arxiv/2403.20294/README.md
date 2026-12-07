# `arxiv-2403.20294` — Invertibility of Discrete-Time Linear Systems with Sparse Inputs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, under standard Lean axioms, of all definitions, lemmas, propositions,
theorems, corollaries, and concrete network examples from:

> Kyle Poe, Enrique Mallada, and René Vidal, *"Invertibility of Discrete-Time Linear Systems with
> Sparse Inputs"*, `arXiv:2403.20294v1`
> (`cdc2024_kpoe_sparse-inversion.tex`).

## Formalization Notes

Source: Kyle Poe, Enrique Mallada, and René Vidal, *"Invertibility of Discrete-Time Linear Systems
with Sparse Inputs"*, `arXiv:2403.20294v1`
(`cdc2024_kpoe_sparse-inversion.tex`).

Below we document statement discrepancies identified during formalization in `arXiv:2403.20294v1`,
along with the corresponding Lean counterexamples and amended statements.

---

### 1. Finite Stabilization of the Strongly $s$-Sparse Reachable Sets $\mathcal{T}_k(s)$

1. **Source location (`arXiv:2403.20294v1`)**: `cdc2024_kpoe_sparse-inversion.tex`, Section III.A,
   Proposition 2 (lines 329–336):
   > For every $s$, $\mathcal{T}(s)$ is a finite subspace arrangement. Furthermore, defining
   > $\mathcal{T}_k(s) := \bm{\mathcal{C}}_k(\ker \bm{\Gamma}_k \cap \langle \Delta_s \rangle^k)$,
   > there exists $N$ such that $\mathcal{T}_N(s) = \mathcal{T}_{N+1}(s) = \mathcal{T}(s)$.

2. **Note**: Unlike the weakly $s$-sparse unobservable approximations
   $\mathcal{V}_k(s)$, which form a decreasing chain in the well-founded colexicographic
   dimensional order $(\mathbb{N}^n, \prec)$, the strongly $s$-sparse reachable approximations
   $\mathcal{T}_k(s)$ form an *increasing* chain $\mathcal{T}_k(s) \subseteq \mathcal{T}_{k+1}(s)$.
   Because $(\mathbb{N}^n, \prec)$ is not bounded above when lower-dimensional components accumulate
   (e.g., $(1, 0) \prec (2, 0) \prec (3, 0) \prec \cdots$ in $\mathbb{N}^2$), $\mathcal{T}_k(s)$
   need not stabilize in finitely many steps when $0 < s < m$. Specifically, consider the
   $2$-state, $2$-input, $1$-output linear system $\Sigma = (\bm{A}, \bm{B}, \bm{C}, \bm{D})$ with
   $s = 1$:
   $$\bm{A} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}, \quad
     \bm{B} = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}, \quad
     \bm{C} = \begin{bmatrix} 0 & 1 \end{bmatrix}, \quad
     \bm{D} = \begin{bmatrix} 0 & 1 \end{bmatrix}.$$
   At step $k = 1$, $\mathcal{T}_1(1) = \mathrm{span}\{(0, 1)^\top\}$. From any nonzero state
   $\alpha (j, 1)^\top$, maintaining $\bm{C}\bm{x} + \bm{D}\bm{u} = \alpha + u_2 = 0$ with a
   $1$-sparse input forces $\bm{u} = (0, -\alpha)^\top$, mapping the state to
   $\alpha (j + 1, 1)^\top$. By induction, for every $k \ge 1$,
   $$\mathcal{T}_k(1) = \bigcup_{j = 0}^{k - 1} \mathrm{span}\left\{\begin{bmatrix} j \\ 1 \end{bmatrix}\right\}, \qquad
     \mathcal{T}(1) = \bigcup_{j = 0}^{\infty} \mathrm{span}\left\{\begin{bmatrix} j \\ 1 \end{bmatrix}\right\},$$
   so $\mathcal{T}_N(1) \neq \mathcal{T}_{N+1}(1)$ for all $N \ge 1$, and $\mathcal{T}(1)$ is a
   countably infinite union of distinct lines in $\mathbb{R}^2$ that cannot be covered by finitely
   many proper subspaces nor equal to $\mathbb{R}^2$.

3. **Compiling Lean counterexamples**: In `Papers/arxiv_2403_20294/GeometricAndRank.lean`:
   - `Papers.arxiv_2403_20294.shearReachCounterexample`
   - `Papers.arxiv_2403_20294.shearReachCounterexample_stronglySparseApprox_eq`
   - `Papers.arxiv_2403_20294.counterexample_stronglySparseReach_not_stabilize`
   - `Papers.arxiv_2403_20294.counterexample_stronglySparseReach_not_finite`

4. **Amended statements**: In `Papers/arxiv_2403_20294/GeometricAndRank.lean`:
   - Every finite-horizon set $\mathcal{T}_k(s)$ is unconditionally a finite subspace arrangement
     (`LinearSystem.isFiniteSubspaceArrangement_stronglySparseApprox`), monotone in $k$
     (`LinearSystem.monotone_stronglySparseApprox`), with union $\mathcal{T}(s)$
     (`LinearSystem.iUnion_stronglySparseApprox_eq`) and exact one-step recursion Corollary 1
     (`LinearSystem.stronglySparseApprox_succ`).
   - Over the uncountable field $\mathbb{R}$, $\mathcal{T}(s)$ is a finite subspace arrangement if
     and only if there exists $N \in \mathbb{N}$ with
     $\mathcal{T}_N(s) = \mathcal{T}_{N+1}(s) = \mathcal{T}(s)$
     (`LinearSystem.isFiniteSubspaceArrangement_stronglySparseReachSet_iff`), which holds
     unconditionally in the full-support regime $m \le s$
     (`LinearSystem.isFiniteSubspaceArrangement_stronglySparseReachSet_of_le`) as well as on both
     four-node network systems $\Sigma_0, \Sigma_1$ in Section IV
     (`networkSystem_zero_isFiniteSubspaceArrangement_stronglySparseReachSet`,
     `networkSystem_one_isFiniteSubspaceArrangement_stronglySparseReachSet`).
   - Importantly, the geometric characterization Proposition 3
     (`LinearSystem.isLeftSparseInvertible_geom_tfae`) and the rank characterization Proposition 4
     do not depend on finite stabilization of $\mathcal{T}(2s)$.

---

### 2. Boundary Equality $N \le \nu_{2s}$ ($d_s \le \nu_{2s}$) in Proposition 4

1. **Source location (`arXiv:2403.20294v1`)**: `cdc2024_kpoe_sparse-inversion.tex`, Section III.B,
   Proposition 4 (lines 375–380) and inherent delay remark (line 399):
   > The system $\Sigma$ is $s$-sparse invertible if and only if there exists $N < \nu_{2s}$ s.t.
   > for any $S = (S_0, S_1, \ldots, S_N) \in \Delta_{2s}^{N+1}$,
   > $\mathrm{rank}\,\bm{\Gamma}_S - \mathrm{rank}\,\bm{\Gamma}_{\sigma(S)} = |S_0|$. ... By
   > definition, if $d_s$ is finite, $d_s < \nu_{2s}$.

2. **Note**: In the contrapositive argument on line 392, assuming the rank
   condition fails at horizon $N = \nu_{2s}$ yields a nonzero element in
   $\bm{B}(\ker \bm{D} \cap \langle \Delta_{2s} \rangle) \cap \mathcal{V}_{\nu_{2s}}(2s) =
   \bm{B}(\ker \bm{D} \cap \langle \Delta_{2s} \rangle) \cap \mathcal{V}(2s)$; this establishes the
   existence of $N \le \nu_{2s}$ (so $d_s \le \nu_{2s}$), rather than strict inequality
   $N < \nu_{2s}$. On the scalar unit-delay system $\Sigma = (0, 1, 1, 0)$ ($n = m = p = s = 1$),
   $\bm{\gamma}_0(\bm{u}) = (0, u_0, u_1, \ldots)$ is injective (with inherent delay $d_1 = 1$), while
   $\mathcal{V}_0(2) = \mathbb{R}^1$ and $\mathcal{V}_k(2) = \{0\}$ for all $k \ge 1$, giving
   $\nu_2 = 1$ (under both $0$-indexed and $1$-indexed conventions) and $d_1 = \nu_2 = 1$. The
   Section IV.B network example $\Sigma_1$ likewise satisfies $d_1 = \nu_2 = 1$.

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2403_20294.unitDelayCounterexample` and
     `Papers.arxiv_2403_20294.counterexample_not_exists_delay_lt_weakSparseObsIndex` in
     `Papers/arxiv_2403_20294/GeometricAndRank.lean`.
   - `Papers.arxiv_2403_20294.networkSystem_one_inherentSparseDelay_eq_weakSparseObsIndex` in
     `Papers/arxiv_2403_20294/Examples.lean`.

4. **Amended statements**: In `Papers/arxiv_2403_20294/GeometricAndRank.lean`:
   - `LinearSystem.isLeftSparseInvertible_iff_exists_delay_le` proves that $\Sigma$ is left
     $s$-sparse invertible if and only if there exists $N \le \nu_{2s}$ with
     `IsSparseInvertibleWithDelay s N`.
   - `LinearSystem.inherentSparseDelay_le_weakSparseObsIndex` proves $d_s \le \nu_{2s}$.

---

### 3. Omitted Existential Quantifier $\exists z \in \mathbb{C}$ in Corollary 2

1. **Source location (`arXiv:2403.20294v1`)**: `cdc2024_kpoe_sparse-inversion.tex`, Section III.C,
   unlabelled Corollary (lines 436–442):
   > $\Sigma$ is left $\mathcal{U}_1(s)$-invertible if and only if $\forall S \in \Delta_{2s}$,
   > $\mathrm{rank}\,\begin{bmatrix} \bm{A} - z\bm{I} & \bm{B}_S \\ \bm{C} & \bm{D}_S \end{bmatrix} = n + |S|$.

2. **Note**: Corollary 2 specializes Proposition 5 (lines 426–428) to period
   $\tau = 1$, where Proposition 5 quantifies $\exists z \in \mathbb{C}$, but the quantifier on $z$
   was omitted in the typeset corollary. Under a universal reading ($\forall z \in \mathbb{C}$), the
   statement does not hold: for $\Sigma = (0, 1, 1, 1)$ ($n = m = p = s = 1$),
   $\bm{\gamma}_0(\bm{u})_0 = u_0$ and $\Sigma$ is classically (hence left $\mathcal{U}_1(1)$-)
   invertible, yet at $S = \{0\}$ and $z = -1$ the Rosenbrock matrix $\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$
   has rank $1 < 2 = n + |S|$.

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2403_20294.counterexample_constantSupport_forall_z` on
   `Papers.arxiv_2403_20294.constSupportCounterexample` in `Papers/arxiv_2403_20294/Spectral.lean`.

4. **Formalized statement**: `LinearSystem.isLeftSetInvertible_constantSupport_iff` in
   `Papers/arxiv_2403_20294/Spectral.lean` proves the $\tau = 1$ equivalence with explicit
   $\exists z \in \mathbb{C}$.

---

### 4. Period Bounds in Proposition 6 and Corollary 3

1. **Source location (`arXiv:2403.20294v1`)**: `cdc2024_kpoe_sparse-inversion.tex`, Section III.C,
   Proposition 6 (lines 447–454) and Corollary 3 (lines 478–487):
   - Proposition 6 tests $\forall i \in I, \forall \tau \le c(\mathcal{T}(2s)), \forall S \in \Delta_{2s}^\tau, \forall z \in \mathbb{C}$.
   - Corollary 3 tests $\forall N \le \tau_{2s} + c(\mathcal{T}(2s)), \forall M < N, \forall S \in \Delta_{2s}^N, \forall z \in \mathbb{C}$.

2. **Note**:
   - **Positivity of period $\tau > 0$ in Proposition 6**: With $\mathbb{N} = \{0, 1, 2, \ldots\}$
     (Section II.A, line 112), $\tau = 0$ and $z = 1$ give $(\bm{A}^0 - 1 \cdot \bm{I})\bm{\Psi}_i = 0$
     and zero input columns, so the matrix has rank $0 < \dim V_i$ whenever $\mathcal{T}(2s) \neq \{0\}$,
     even on left $s$-sparse invertible systems (such as $\Sigma = (0, 1, 1, 0)$).
   - **Intersection-arrangement size $c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$ vs. $c(\mathcal{T}(2s))$**:
     In the proof of $(\Leftarrow)$ of Proposition 6 (lines 462–466), an output-nulling trajectory
     $\bm{x}_k \in \mathcal{T}(2s) \cap \mathcal{V}(2s)$ visits some ambient subspace $V \subseteq \mathcal{T}(2s)$
     twice within $\tau \le c(\mathcal{T}(2s))$ steps, and line 465 asserts the existence of a
     linear feedback $\bm{F} : V \to \langle S \rangle$ rendering all of $V$ output-nulling and
     $(\bm{A}^\tau + \bm{\mathcal{C}}_\tau \bm{F})$-invariant. However, vectors in
     $V \setminus \mathcal{V}(2s)$ (or in distinct components of $\mathcal{T}(2s) \cap \mathcal{V}(2s)$
     inside $V$) need not admit any output-nulling input on support $S$. Consider the $2$-state,
     $6$-input, $4$-output system $\Sigma = (\bm{A}, \bm{B}, \bm{C}, \bm{D})$ at $s = 1$:
     $$\bm{A} = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \quad
       \bm{B} = \begin{bmatrix} \bm{I}_2 & \bm{0}_{2 \times 4} \end{bmatrix}, \quad
       \bm{C} = \begin{bmatrix} 1 & 0 \\ 1 & 0 \\ 0 & 1 \\ 0 & 1 \end{bmatrix}, \quad
       \bm{D} = \begin{bmatrix} \bm{0}_{4 \times 2} & -\bm{I}_4 \end{bmatrix}.$$
     Here $\mathcal{T}_1(2) = \mathcal{T}(2) = \mathbb{R}^2$ (via support $\{0, 1\}$), so
     $\tau_2 = 1$ and $c(\mathcal{T}(2)) = 1$, while
     $\mathcal{V}(2) = \mathrm{span}\{\bm{e}_1\} \cup \mathrm{span}\{\bm{e}_2\}$ has size $2$, and
     an alternating period-$2$ pair of $1$-sparse inputs produces identically zero output, so
     $\Sigma$ is *not* left $1$-sparse invertible. Yet for $\tau = 1 \le c(\mathcal{T}(2)) = 1$ in
     Proposition 6 (with $V_0 = \mathbb{R}^2$, $\bm{\Psi}_0 = \bm{I}_2$) and for all
     $N \le \tau_2 + c(\mathcal{T}(2)) = 2$, $M < N$ in Corollary 3, every $S \in \Delta_2^\tau$
     (resp. $\Delta_2^N$) and every $z \in \mathbb{C}$ achieves full column rank; the rank drop
     occurs at period $\tau = 2 = c(\mathcal{T}(2) \cap \mathcal{V}(2))$ ($N = 3, M = 1$).

3. **Compiling Lean counterexamples**: In `Papers/arxiv_2403_20294/Spectral.lean`:
   - `Papers.arxiv_2403_20294.counterexample_spectral_tau_zero`
   - `Papers.arxiv_2403_20294.periodTwoSpectralCounterexample`
   - `Papers.arxiv_2403_20294.counterexample_spectral_bound_cT`
   - `Papers.arxiv_2403_20294.counterexample_cor3_bound_cT`

4. **Amended statements**: In `Papers/arxiv_2403_20294/Spectral.lean`:
   - Forward necessity holds for *all* $0 < \tau$ and $M < N$
     (`LinearSystem.basisSpectralMatrix_rank_eq_of_isLeftSparseInvertible`,
     `LinearSystem.reachSpectralMatrix_rank_eq_of_isLeftSparseInvertible`).
   - Applying subspace avoidance on a minimal cover of the invariant intersection arrangement
     $\mathcal{T}(2s) \cap \mathcal{V}(2s)$ yields exact necessary and sufficient characterizations
     with period bound $0 < \tau \le c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$ (and product upper
     bound $\tau \le c(\mathcal{T}(2s)) \cdot c(\mathcal{V}(2s))$) in Proposition 6
     (`LinearSystem.isLeftSparseInvertible_iff_basisSpectralMatrix_rank`,
     `LinearSystem.isLeftSparseInvertible_iff_basisSpectralMatrix_rank_mul_le`) and horizon bound
     $N \le \tau_{2s} + c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$ (under finite arrangement of
     $\mathcal{T}(2s)$) in Corollary 3 (`LinearSystem.isLeftSparseInvertible_iff_reachSpectralMatrix_rank`).

## Source & Attribution

- **Title**: *Invertibility of Discrete-Time Linear Systems with Sparse Inputs*
- **Author(s)**: Kyle Poe, Enrique Mallada, Rene Vidal
- **Copyright**: Copyright © 2024 Kyle Poe, Enrique Mallada, Rene Vidal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.20294 (`arXiv:2403.20294v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in `arXiv:2403.20294v1` (Sections II–V) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or unproved
conjectural assumptions. Every declaration specific to this paper resides in
`namespace Papers.arxiv_2403_20294`:

1. **Classical Discrete-Time Linear Systems and Left Invertibility (Sections II.A–II.B)**:
   Finite-dimensional discrete-time linear systems
   $\Sigma = (\bm{A}, \bm{B}, \bm{C}, \bm{D}) \in \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m} \times \mathbb{R}^{p \times n} \times \mathbb{R}^{p \times m}$,
   finite-horizon observability $\bm{\mathcal{O}}_N$, Toeplitz Markov-parameter response
   $\bm{\Gamma}_N$, reversed-power controllability $\bm{\mathcal{C}}_N$, block identities (1)–(3),
   weakly unobservable and strongly reachable subspaces $\mathcal{V}(m), \mathcal{T}(m)$ with
   Kalman observability/controllability inclusions, the complex Rosenbrock system matrix
   $\bm{R}(z)$, and the four-way equivalence of Theorem 1 (`LinearSystem.isLeftInvertible_tfae`).
2. **Finite Subspace Arrangements and Dimensional Order (Section II.C)**:
   Finite subspace arrangements $\mathcal{A} = \bigcup_{i \in [\![c]\!]} U_i \subseteq \mathbb{R}^n$,
   canonical permutation-uniqueness of minimal covers over $\mathbb{R}$, well-definedness of the
   arrangement size $c(\mathcal{A})$ and dimension vector $\bm{d}(\mathcal{A}) \in \mathbb{N}^n$,
   well-foundedness and strict inclusion monotonicity of the colexicographic dimensional order
   $(\mathbb{N}^n, \preceq)$, closure under finite unions, intersections, Minkowski sums, Cartesian
   products, linear images, and linear preimages, and countable subspace avoidance over $\mathbb{R}$.
3. **Geometric and Rank-Based Sparse Invertibility Characterizations (Sections III.A–III.B, V.D)**:
   Left $\mathcal{U}$-invertibility and left $s$-sparse invertibility, the set operator $f_s$ and
   Lemma 1 ($f_s^k(\mathbb{R}^n) = \mathcal{V}_k(s)$), Proposition 1 establishing that
   $\mathcal{V}(s)$ is a finite subspace arrangement stabilizing at the weak $s$-sparse
   observability index $\nu_s$ with $c(\mathcal{V}(s)) \le \binom{m}{s}^{\nu_s}$, Corollary 1 and
   the characterization of when $\mathcal{T}(s)$ stabilizes to a finite subspace arrangement,
   Proposition 3 (`LinearSystem.isLeftSparseInvertible_geom_tfae`), the Section V.D strong
   observability criterion $\mathcal{V}(2s) = \{0\}$, and Proposition 4 characterizing left
   $s$-sparse invertibility via finite delay $d_s \le \nu_{2s}$.
4. **Spectral Sparse Invertibility Characterizations (Section III.C)**:
   Support-generalized Rosenbrock pencils $\bm{R}_S(z)$, $\tau$-periodic sparse input classes
   $\mathcal{U}_\tau(s)$ ($\tau > 0$), Lemma 2, Proposition 5, Corollary 2 (constant-support
   characterization with $\exists z \in \mathbb{C}$), Proposition 6 (basis-restricted spectral test
   up to period $0 < \tau \le c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$), and Corollary 3
   (basis-free spectral test up to horizon $\tau_{2s} + c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$).
5. **Four-Node Cyclic Network with Edge Attacks (Section IV)**:
   Full analysis of $\Sigma_\alpha$ ($\alpha \in \{0, 1\}$, $n = m = 4$, $p = 3$), establishing
   classical left non-invertibility ($p < m$), the $2$-line arrangement
   $\mathcal{V}(1) = \langle \{2\} \rangle \cup \langle \{4\} \rangle$ ($c(\mathcal{V}(1)) = 2$) and
   failure of left $1$-sparse invertibility at $\alpha = 0$ via both geometric and $z = -1$
   spectral witnesses, and left $1$-sparse invertibility with delay $d_1 = \nu_2 = 1$ at
   $\alpha = 1$.

Four boundary/quantifier discrepancies in `arXiv:2403.20294v1` — finite stabilization of the
increasing sequence $\mathcal{T}_k(s)$, equality $d_s = \nu_{2s}$ in Proposition 4, the omitted
$\exists z \in \mathbb{C}$ quantifier in Corollary 2, and the intersection-arrangement period bound
$0 < \tau \le c(\mathcal{T}(2s) \cap \mathcal{V}(2s))$ in Proposition 6 and Corollary 3 — are
documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`cdc2024_kpoe_sparse-inversion.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2403_20294.lean` | Re-exports all modules below |
| Sections II.A–II.B, III preamble (notation, block matrices, rollout, definitions) | `Papers/arxiv_2403_20294/Defs.lean` | `seqSlice`, `seqShift`, `tupleShift`, `coordSubspace`, `sparseSupports`, `sparseVectors`, `LinearSystem`, `obsMatrix`, `respMatrix`, `ctrbMatrix`, `stateTraj`, `infResponse`, `zeroResponse`, `weaklyUnobsSubspace`, `stronglyReachSubspace`, `rosenbrockMatrix`, `IsLeftInvertible`, `IsLeftSetInvertible`, `IsLeftSparseInvertible` |
| Section II.C (finite subspace arrangements, dimension vectors, dimensional order) | `Papers/arxiv_2403_20294/SubspaceArrangement.lean` | `IsFiniteSubspaceArrangement`, `arrangementSize`, `minimal_cover_unique_perm`, `dimCount`, `dimVector`, `DimOrderLe`, `DimOrderLt`, `wellFounded_dimOrderLt`, `arrangementLt_of_ssubset`, `exists_eq_succ_of_antitone_arrangement`, `isFiniteSubspaceArrangement_iUnion_nat_iff` |
| Section II.B, Theorem 1 | `Papers/arxiv_2403_20294/ClassicalInvertibility.lean` | `LinearSystem.isLeftInvertible_iff_geom`, `LinearSystem.isLeftInvertible_iff_exists_rank_sub`, `LinearSystem.isLeftInvertible_iff_exists_rosenbrock_rank`, `LinearSystem.isLeftInvertible_tfae`, `LinearSystem.not_isLeftInvertible_of_lt` |
| Sections III.A–III.B, V.D (arrangements $\mathcal{V}(s), \mathcal{T}(s)$, geometric & rank criteria) | `Papers/arxiv_2403_20294/GeometricAndRank.lean` | `LinearSystem.weaklySparseUnobsSet`, `LinearSystem.weaklySparseStep`, `LinearSystem.iterate_weaklySparseStep_univ`, `LinearSystem.isFiniteSubspaceArrangement_weaklySparseUnobsSet`, `LinearSystem.weakSparseObsIndex`, `LinearSystem.stronglySparseReachSet`, `LinearSystem.stronglySparseApprox_succ`, `LinearSystem.isFiniteSubspaceArrangement_stronglySparseReachSet_iff`, `LinearSystem.isLeftSparseInvertible_geom_tfae`, `LinearSystem.IsSparseInvertibleWithDelay`, `LinearSystem.isLeftSparseInvertible_iff_exists_delay_le`, `LinearSystem.inherentSparseDelay`, `shearReachCounterexample`, `unitDelayCounterexample` |
| Section III.C (periodic & general spectral criteria) | `Papers/arxiv_2403_20294/Spectral.lean` | `periodicSparseInputSeqs`, `LinearSystem.supportRosenbrockMatrix`, `LinearSystem.not_isLeftSetInvertible_periodic_of_rank_lt`, `LinearSystem.isLeftSetInvertible_periodic_iff_exists_rosenbrock_rank`, `LinearSystem.isLeftSetInvertible_constantSupport_iff`, `basisMatrix`, `LinearSystem.basisSpectralMatrix`, `LinearSystem.isLeftSparseInvertible_iff_basisSpectralMatrix_rank`, `LinearSystem.reachSpectralMatrix`, `LinearSystem.isLeftSparseInvertible_iff_reachSpectralMatrix_rank`, `constSupportCounterexample`, `periodTwoSpectralCounterexample` |
| Section IV (four-node cyclic network with edge attacks) | `Papers/arxiv_2403_20294/Examples.lean` | `networkSystem`, `networkSystem_not_isLeftInvertible`, `networkSystem_zero_weaklySparseUnobsSet_one`, `networkSystem_zero_arrangementSize_weaklySparseUnobsSet_one`, `networkSystem_zero_weaklySparseUnobsSet_two`, `networkSystem_zero_not_isLeftSparseInvertible_one`, `networkSystem_one_rank_CB_colSubmatrix`, `networkSystem_one_isLeftSparseInvertible_one`, `networkSystem_one_inherentSparseDelay_one`, `networkSystem_zero_basisSpectralMatrix_eq_13`, `networkSystem_zero_not_isLeftSparseInvertible_one_spectral`, `networkSystem_one_reachSpectralMatrix_rank` |
