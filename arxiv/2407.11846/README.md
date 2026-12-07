# From Classical to Quantum: Polymorphisms in Non-Commutative Probability (`arXiv:2407.11846v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum:
Polymorphisms in Non-Commutative Probability"* (`arXiv:2407.11846v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems,
and zero unproved conjecture hypotheses.

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while formalizing
Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in Non-Commutative
Probability"* (`arXiv:2407.11846v2`, compiled source `qpoly.tex`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Standard tacit hypotheses
such as nonemptiness and $\sigma$-finiteness in classical Rokhlin disintegration or $\dim \mathscr{H}
\ge 2$ for choosing two orthogonal unit vectors in Section 5.2 are not listed as formalization notes.

---

### 1. Theorem 4.3 (Eqs. (4.2)–(4.3), `qpoly.tex:498–554`): Dilation-Space Projections vs. Canonical RKHS Radon–Nikodym Compression

#### Compiled source statement
In Section 4 (`qpoly.tex:498–511`), Theorem 4.3 states that for a quantum polymorphism
$Q_1 \leftarrow Q \rightarrow Q_2$ acting in a Hilbert space $\mathscr{H}$, there exist commuting
projection-valued measures $P_1 \colon \mathscr{B}_{X_1} \to \mathscr{H}$ and
$P_2 \colon \mathscr{B}_{X_2} \to \mathscr{H}$ such that for all $B \in \mathscr{B}_{X_2}$ and
$A \in \mathscr{B}_{X_1}$,
$$
  \frac{dQ(\cdot \times B)}{dQ_1} = P_2(B), \qquad
  \frac{dQ(A \times \cdot)}{dQ_2} = P_1(A),
$$
where $\frac{dL}{dK}$ denotes the operator Radon–Nikodym derivative defined in Theorem 3.6
and Remark 3.7(3) (specifically Eq. (3.7)) as the unique positive contraction
$0 \le \Gamma \le I_{\mathscr{K}_K}$ on the reproducing kernel Hilbert space $\mathscr{K}_K$ of $K$
satisfying $L(s, t) = V_s^* \Gamma V_t$. (In addition, line 548 of the proof writes
$K(A_1, A_2) := Q_1(A_1 \times A_2)$ as a clerical typo for $Q_1(A_1 \cap A_2)$.)

#### Mathematical discrepancy and compiling counterexample
1. **Ambient Hilbert space vs. dilation space**: As shown in the proof (Eq. (4.4),
   `qpoly.tex:514–524`), $P_1(A) = P(A \times X_2)$ and $P_2(B) = P(X_1 \times B)$ are commuting
   projection-valued measures on the Naimark dilation space $\mathscr{K}$ of $Q$, rather than on
   $\mathscr{H}$ itself (where non-projective POVMs admit no self-space projection dilation).
2. **Non-minimal Kolmogorov sandwich vs. canonical RKHS compression**: Because the marginal
   factorization $W_1(A) = P_1(A) V \colon \mathscr{H} \to \mathscr{K}$ spans only the first-factor
   cyclic subspace inside the joint dilation space $\mathscr{K}$, $P_2(B)$ acts as a Kolmogorov
   sandwich operator $Q((A_1 \cap A_2) \times B) = W_1(A_1)^* P_2(B) W_1(A_2)$ on $\mathscr{K}$,
   whereas the canonical RKHS Radon–Nikodym derivative $\frac{dQ(\cdot \times B)}{dQ_1}$ on the
   marginal RKHS $\mathscr{H}_{Q_1}$ equals the isometric compression $\iota_1^* P_2(B) \iota_1$
   along the canonical pullback isometry $\iota_1 \colon \mathscr{H}_{Q_1} \hookrightarrow
   \mathscr{K}$. When $\iota_1(\mathscr{H}_{Q_1})$ is not invariant under $P_2(B)$, this compression
   is a strict contraction that is not idempotent and therefore cannot equal the value of any
   projection-valued measure.

On the nonempty standard Borel spaces $X_1 = X_2 = \mathrm{Bool}$ and separable Hilbert space
$\mathscr{H} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), `uniformQubitPOVM` assigns
$\frac{1}{4} I_{\mathscr{H}}$ to each atom of $\mathrm{Bool} \times \mathrm{Bool}$, with marginals
`uniformMarginalPOVM` assigning $\frac{1}{2} I_{\mathscr{H}}$ to $\{\mathrm{true}\}$ and
$\{\mathrm{false}\}$. In `Papers/arxiv_2407_11846/QuantumPolymorphismWitnesses.lean`:
- `Papers.arxiv_2407_11846.isQuantumPolymorphism_uniformQubitPOVM` verifies all hypotheses of
  Definition 4.1 and Theorem 4.3;
- `Papers.arxiv_2407_11846.radonNikodymDeriv_uniformQubitPOVM_true_eq_half_id` and
  `Papers.arxiv_2407_11846.radonNikodymDeriv_uniformQubitPOVM_true_not_idempotent` prove that for
  $B = \{\mathrm{true}\}$, the canonical RKHS Radon–Nikodym derivative
  $\Gamma = \frac{dQ(\cdot \times \{\mathrm{true}\})}{dQ_1}$ equals $\frac{1}{2} I$ and satisfies
  $\Gamma^2 \ne \Gamma$;
- `Papers.arxiv_2407_11846.not_exists_pvm_eq_radonNikodymDeriv_uniformQubitPOVM` and
  `Papers.arxiv_2407_11846.not_exists_self_space_dilation_uniformQubitPOVM` prove that no
  projection-valued measure can equal $\Gamma$ and no commuting projection dilation exists on
  $\mathscr{H}$ itself.

#### Amended statements formalized
In `Papers/arxiv_2407_11846/QuantumPolymorphisms.lean`, both the dilation-space commuting-PVM
factorization and the canonical RKHS Radon–Nikodym compression identity are proved unconditionally:
- `Papers.arxiv_2407_11846.naimarkFstPVM_proj_comm_naimarkSndPVM_proj`,
  `Papers.arxiv_2407_11846.quantumPolymorphism_op_prod_eq_naimark`,
  `Papers.arxiv_2407_11846.sliceFstKernel_eq_kolmogorov_radonNikodym`, and
  `Papers.arxiv_2407_11846.sliceSndKernel_eq_kolmogorov_radonNikodym` establish the commuting
  dilation-space PVMs $P_1, P_2$ on `Q.NaimarkSpace` and their Kolmogorov sandwich identities;
- `Papers.arxiv_2407_11846.radonNikodymDeriv_sliceFstKernel_eq_compression` and
  `Papers.arxiv_2407_11846.radonNikodymDeriv_sliceSndKernel_eq_compression` prove that the
  canonical RKHS Radon–Nikodym derivatives equal $\iota_1^* P_2(B) \iota_1$ and
  $\iota_2^* P_1(A) \iota_2$.

---

### 2. Theorem 4.6 (Eqs. (4.7)–(4.8), `qpoly.tex:581–628`): Tensor-Product Dilation Projections vs. Canonical RKHS Compression

#### Compiled source statement
In Theorem 4.6 (`qpoly.tex:598–606`, with line 624 writing $\mathscr{H} \otimes \mathscr{H}$ for the
completed dilation tensor product $\mathscr{K} \mathbin{\widehat{\otimes}} \mathscr{K}$), the paper
states that for $Q_1 \otimes Q_2$ on $\mathscr{H} \mathbin{\widehat{\otimes}} \mathscr{H}$,
$$
  \frac{d(Q_1 \otimes Q_2)(\cdot \times B)}{d(Q_1 \otimes Q_2)(\cdot \times X_2)}
  = I \otimes P_2(B), \qquad
  \frac{d(Q_1 \otimes Q_2)(A \times \cdot)}{d(Q_1 \otimes Q_2)(X_1 \times \cdot)}
  = P_1(A) \otimes I.
$$

#### Mathematical discrepancy and compiling counterexample
Exactly as in Theorem 4.3, $I_{\mathscr{K}} \mathbin{\widehat{\otimes}} P_2(B)$ and
$P_1(A) \mathbin{\widehat{\otimes}} I_{\mathscr{K}}$ are commuting projection-valued measures on
$\mathscr{K} \mathbin{\widehat{\otimes}} \mathscr{K}$ serving as Kolmogorov sandwich operators for
the non-minimal dilation factorization $W_1^{\otimes}(A) = (P_1(A) \mathbin{\widehat{\otimes}} I)
(V \mathbin{\widehat{\otimes}} V)$, whereas the canonical RKHS Radon–Nikodym derivatives on the
marginal RKHS spaces equal their isometric compressions and need not be idempotent.

In `Papers/arxiv_2407_11846/QuantumPolymorphismWitnesses.lean`:
- `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_uniformMarginalPOVM_true_eq_half_id`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_uniformMarginalPOVM_true_not_idempotent`, and
  `Papers.arxiv_2407_11846.not_exists_pvm_eq_radonNikodymDeriv_prod_uniformMarginalPOVM` prove
  that for `uniformMarginalPOVM.prod uniformMarginalPOVM` at $B = \{\mathrm{true}\}$, the canonical
  RKHS Radon–Nikodym derivative equals $\frac{1}{2} I$, is not idempotent, and cannot equal any
  projection-valued measure.

#### Amended statements formalized
In `Papers/arxiv_2407_11846/QuantumPolymorphisms.lean`:
- `Papers.arxiv_2407_11846.prod_op_prod_eq_dilation`,
  `Papers.arxiv_2407_11846.prod_sliceFstKernel_eq_kolmogorov_radonNikodym`, and
  `Papers.arxiv_2407_11846.prod_sliceSndKernel_eq_kolmogorov_radonNikodym` prove the tensor
  dilation identity (Eq. (4.6)) and Kolmogorov sandwich identities on
  `Completion (K ⊗[ℂ] K)`;
- `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_sliceFstKernel_eq_compression` and
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_sliceSndKernel_eq_compression` prove the exact
  canonical RKHS compression formulas.

---

### 3. Proof of Lemma 4.2 (`qpoly.tex:493–494`): Off-Diagonal Terms in Overlapping Sum of Squares

#### Compiled source step
In the proof of Lemma 4.2 (`qpoly.tex:493–494`), for arbitrary measurable sets
$(A_i)_{i=1}^n \subseteq \mathscr{B}_X$ and vectors $(h_i)_{i=1}^n \subseteq \mathscr{H}$, the
displayed calculation writes
$$
  \sum_{i, j} \langle P(A_i) V h_i, P(A_j) V h_j \rangle_{\mathscr{K}}
  = \sum_i \| P(A_i) V h_i \|_{\mathscr{K}}^2 \ge 0.
$$

#### Mathematical discrepancy and compiling counterexample
The conclusion of Lemma 4.2 ($K(A, B) = Q(A \cap B)$ is positive semidefinite) holds unconditionally
because the left-hand side equals $\bigl\| \sum_i P(A_i) V h_i \bigr\|_{\mathscr{K}}^2 \ge 0$,
whereas dropping the off-diagonal terms $i \ne j$ requires pairwise disjointness of $(A_i)$ so that
$P(A_i) P(A_j) = P(A_i \cap A_j) = 0$. When $A_1 = A_2 = \mathrm{Set.univ}$ and $h_1 = h_2 = e_0$,
the left-hand side equals $4$ while $\sum_i \| P(A_i) V h_i \|^2 = 2$; this is proved in
`Papers.arxiv_2407_11846.povm_interKernel_overlapping_sum_ne_sum_norm_sq`
(`Papers/arxiv_2407_11846/QuantumPolymorphismWitnesses.lean`).

#### Repaired proof step formalized
In `Papers/arxiv_2407_11846/QuantumPolymorphisms.lean`,
`Papers.arxiv_2407_11846.povm_interKernel_quadratic_eq_norm_sum_sq` proves the general identity
$\sum_{i,j} \langle h_i, Q(A_i \cap A_j) h_j \rangle = \bigl\| \sum_i P(A_i) V h_i \bigr\|^2$ for
arbitrary measurable sets (yielding `Papers.arxiv_2407_11846.posSemidef_povm_interKernel`), and
`Papers.arxiv_2407_11846.povm_interKernel_quadratic_eq_sum_norm_sq` proves the diagonal
sum-of-squares formula under `Pairwise (Disjoint on A)`.

## Source & Attribution

- **Title**: *From Classical to Quantum: Polymorphisms in Non-Commutative Probability*
- **Author(s)**: Palle E. T. Jorgensen, James Tian
- **Copyright**: Copyright © 2024 Palle E. T. Jorgensen, James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11846 (`arXiv:2407.11846v2`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, proposition, lemma, theorem, corollary, remark, and concrete structural
observation in Sections 2–5 of `qpoly.tex` (`arXiv:2407.11846v2`) is
formalized inside `namespace Papers.arxiv_2407_11846` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Section 2 — Commutative polymorphisms and Rokhlin disintegration** (`Classical.lean`,
   `ClassicalWitnesses.lean`):
   - Classical polymorphisms `IsClassicalPolymorphism ν μ₁ μ₂` (`ν.fst = μ₁ ∧ ν.snd = μ₂`) on
     general measurable spaces and single-space specializations on `X × X`.
   - Forward and backward Markov conditional kernels `forwardCondKernel ν` and
     `backwardCondKernel ν` on nonempty standard Borel spaces with $\sigma$-finite marginals,
     measure-product disintegrations (Eq. (2.1)), rectangle Lebesgue and Bochner integral
     disintegrations (Eq. (2.2)), equivalence of measure-level and rectangle-level
     disintegrations, and almost-everywhere uniqueness.
   - Intended-domain witnesses: Dirac point-mass polymorphisms, continuous Lebesgue diagonal
     polymorphism on $\mathbb{R}$, and an asymmetric non-deterministic coupling on
     $\mathrm{Bool} \times \mathrm{Bool}$.

2. **Section 3 — Positive operator-valued measures, covariance operators, and RKHS Radon–Nikodym
   theory** (`POVMFoundations.lean`):
   - Weak measurability into separable complex Hilbert spaces and measurability of norms and inner
     products (`OperatorDilation.IsWeaklyMeasurable`).
   - Covariance operators `OperatorDilation.covarianceOperator` (Eq. (3.1)), Bochner
     integrability of the rank-one ket-bra integrand $s \mapsto |G(s)\rangle\langle F(s)|$, and
     Proposition 3.2 (under the square-integrability hypothesis in Eq. (3.2)): trace-class
     membership and canonical trace formula
     $\mathrm{tr}(C_{F,G}) = \int_S \langle F(s), G(s)\rangle\,\mu(ds)$, instantiated on
     $\ell^2(\mathbb{N}, \mathbb{C})$.
   - Full SOT/weak $\sigma$-additivity characterizations of projection-valued measures
     (`TauCeti.ProjValMeasure`, Definition 3.3) and positive operator-valued measures
     (`OperatorDilation.PosOpValMeasure`, Definition 3.4), Naimark's dilation theorem (Theorem 3.5),
     and operator-valued reproducing kernel Hilbert space factorizations, Loewner kernel ordering,
     and contractive Radon–Nikodym derivatives $\Gamma = dL / dK$ (Theorem 3.6 and Remark 3.7).

3. **Section 4 — Quantum polymorphisms and non-commutative disintegration**
   (`QuantumPolymorphisms.lean`, `QuantumPolymorphismWitnesses.lean`):
   - Quantum polymorphisms (`Q`-version, Definition 4.1), diagonal classical polymorphism bridges,
     and positive semidefiniteness of the POVM intersection kernel $K(A, B) = Q(A \cap B)$
     (Lemma 4.2).
   - Non-commutative disintegration (Theorem 4.3), slice Loewner domination (Corollary 4.4),
     marginal RKHS pullback isometries and contractions (Corollary 4.5), and tensor-product POVM
     dilations and Radon–Nikodym derivatives on $\mathscr{H} \mathbin{\widehat{\otimes}}
     \mathscr{H}$ (Theorem 4.6), formalized in both dilation-space Kolmogorov sandwich form and
     canonical RKHS compression form (see `## Formalization Notes`).
   - Explicit non-commuting bipartite qubit quantum polymorphism witness and compiling
     Radon–Nikodym counterexamples on $(\mathrm{Bool} \times \mathrm{Bool}, \mathbb{C}^2)$.

4. **Section 5 — Quantum state polymorphisms and operator-valued kernel polymorphisms**
   (`QuantumStates.lean`, `OperatorValuedKernels.lean`):
   - Section 5.1: normal quantum states (`TauCeti.IsDensityState`), pure states and extreme points,
     bipartite partial-trace state polymorphisms `IsStatePolymorphism`, Born-rule bridges to
     classical polymorphisms via product POVMs, and two-qubit product vs. maximally entangled Bell
     state polymorphisms (pure joint state with mixed marginals $\frac{1}{2} I_2$).
   - Section 5.2: state-expected scalar kernels $\mathrm{tr}(\rho K(\cdot, \cdot))$,
     operator-valued kernel polymorphisms, Lemma 5.1 orthogonal rank-one universal linkage on
     $\mathbb{C}^2$ together with the one-dimensional proportionality obstruction on $\mathbb{C}$,
     convexity of $\mathrm{SVK}(K)$ and exact characterization $\mathrm{SVK}(\rho) = \{c \mid c \ge
     0\}$, finite-rank operator-norm approximation of compact operators, trace-class spectral
     expansions, and scalarization RKHS unitary equivalence on $S \times \mathscr{H}$.

## Reusable Foundations (`PaperLib/Analysis/OperatorDilation/`)

Paper-independent operator-dilation, kernel, and partial-trace foundations live in:
- `PaperLib/Analysis/OperatorDilation/OperatorMeasure.lean`
- `PaperLib/Analysis/OperatorDilation/CompletionTensor.lean`
- `PaperLib/Analysis/OperatorDilation/CovarianceOperator.lean`
- `PaperLib/Analysis/OperatorDilation/OperatorKernel.lean`
- `PaperLib/Analysis/OperatorDilation/ProductOperatorMeasure.lean`
- `PaperLib/Analysis/OperatorDilation/NaimarkDilation.lean`
- `PaperLib/Analysis/OperatorDilation/ProductProjectionMeasure.lean`
- `PaperLib/Analysis/OperatorDilation/PartialTrace.lean`
