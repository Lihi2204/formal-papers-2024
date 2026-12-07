# Hilbert Space Separability and the Einstein-Podolsky-Rosen State (`arXiv:2412.01897v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, remarks, and sharpness
examples in `arXiv:2412.01897v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of `arXiv:2412.01897v1`. Theorem 1,
Theorem 2, and Lemma 3 (following the paper's shared theorem/lemma numbering; `main.tex:147-149`,
under the one-parameter Weyl subgroup convention of `main.tex:125, 151, 164`) all hold as stated in
`arXiv:2412.01897v1`; the two items below record omitted scale and non-collinearity guards in prose
remarks, together with their repaired Lean theorems and compiling counterexamples.

### 1. Finite-Accuracy Metric-Ball Remark on Non-Separable Metric Spaces (`main.tex:118`, `arXiv:2412.01897v1`)

- **Source statement (`main.tex:118`)**: In the closing discussion of Section 1, after defining
  $g_\epsilon(x) := \mathrm{Pr}(y \in B_\epsilon(x) \mid \psi_x)$ on a metric space $(X, d)$ for
  $\epsilon > 0$, the text states: *"If, on the other hand, the space $(X, d)$ is not separable ...
  it can be shown that any strategy on a separable Hilbert space gives $g_\epsilon = 0$ (except
  possibly on a countable subset), making the witness robust."*
- **Clarification**: On a general non-separable metric space $(X, d)$, $\{y \in Y: g_\epsilon(y)
  \neq 0\}$ is countable on every $2\epsilon$-separated subset $Y \subseteq X$ (so open
  $\epsilon$-balls centered in $Y$ are pairwise disjoint), and every non-separable metric space
  admits some scale $\epsilon > 0$ and an uncountable $2\epsilon$-separated subset $Y \subseteq X$
  preventing $g_\epsilon \equiv 1$ (`countable_ballGuessingProb_ne_zero_of_separated`,
  `exists_uncountable_separated_of_not_separableSpace`,
  `not_forall_ballGuessingProb_eq_one_of_not_separableSpace`). On Footnote 3's discrete real space
  `BMetric.DiscreteMetric ℝ`, global countability of $\{x \in X : g_\epsilon(x) \neq 0\}$ holds for
  all $0 < \epsilon \le 1$ (`countable_ballGuessingProb_discreteReal_of_le_one`), and on Footnote
  3's space $\ell^\infty(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) ⊤`), $g_\epsilon \equiv 1$
  fails for every $\epsilon > 0$ (`not_forall_ballGuessingProb_eq_one_lp_infty_nat`, specialized at
  $0 < \epsilon \le 1/2$ in `not_separableSpace_lp_infty_nat`). However, global countability of
  $\{x \in X : g_\epsilon(x) \neq 0\}$ on all of $X$ fails whenever $X$ contains an uncountable open
  $\epsilon$-ball:
  1. On Footnote 3's bounded discrete metric space `BMetric.DiscreteMetric ℝ`, at $\epsilon = 2 > 0$
     every open ball $B_2(x)$ equals the whole space, so a point-mass strategy on
     $\ell^2(\mathbb{N})$ achieves $g_2(x) = 1$ for all $x \in \mathbb{R}$
     (`Papers.arxiv_2412_01897.counterexample_ballGuessingProb_large_eps_discreteReal`).
  2. On the non-separable product metric space $\mathbb{R} \times \mathrm{DiscreteMetric}(\mathbb{R})$,
     a single point-mass strategy on $\ell^2(\mathbb{N})$ yields $g_\epsilon(t, 0) = 1$ on the
     uncountable interval $(-\epsilon, \epsilon) \times \{0\}$ simultaneously for every
     $\epsilon > 0$ (`Papers.arxiv_2412_01897.counterexample_ballGuessingProb_all_eps_prod`).
  3. Even on Footnote 3's non-separable space $\ell^\infty(\mathbb{N}, \mathbb{C})$ (which has no
     separable open balls), a single point-mass strategy at $0$ on $\ell^2(\mathbb{N})$ yields
     $g_\epsilon(x) = 1$ on the uncountable open ball $B_\epsilon(0)$ simultaneously for every
     $\epsilon > 0$
     (`Papers.arxiv_2412_01897.counterexample_ballGuessingProb_all_eps_lp_infty_nat`).

### 2. Antiparallel Angles in the Phase-Space Prose Generalization (`main.tex:182`, `arXiv:2412.01897v1`)

- **Source statement (`main.tex:182`)**: Following Lemma 3 (`main.tex:147-149`), the text states:
  *"This lemma can be generalized to arbitrary non-parallel directions in phase space: if
  $W(\cos \theta, \sin \theta)$ ... has eigenvectors and they form an orthonormal basis, then for
  any different angle $\theta'$ the operator $W(\cos \theta', \sin \theta')$ has no eigenvectors."*
- **Clarification**: As indicated by *"non-parallel directions in phase space"* in the first clause,
  the required condition between $\theta$ and $\theta'$ is non-collinearity $\sin(\theta' - \theta)
  \neq 0$ rather than $\theta' \neq \theta$. For antiparallel angles $\theta = 0$ and
  $\theta' = \pi$ ($0 \neq \pi$ in $[0, 2\pi]$, $\sin(\pi - 0) = 0$), Halvorson's representation
  `InnerProductSpace.positionWeyl` on $\ell^2(\mathbb{R})$ satisfies that
  $W(\cos 0, \sin 0) = W(1, 0)$ has an orthonormal eigenbasis while
  $W(\cos \pi, \sin \pi) = W(-1, 0) = W(1, 0)^*$ shares the same unit eigenvectors
  (`Papers.arxiv_2412_01897.counterexample_antiparallel_angles`). The non-collinear
  generalizations under $\sin(\theta' - \theta) \neq 0$ are formalized in
  `no_ray_eigenvector_of_angle_basis`, `no_angle_eigenvector_of_simultaneous_angle_basis`, and
  `no_angle_eigenvector_of_angle_basis_irrational`.

## Source & Attribution

- **Title**: *Hilbert space separability and the Einstein-Podolsky-Rosen state*
- **Author(s)**: Miguel Gallego
- **Copyright**: Copyright © 2024 Miguel Gallego (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01897 (`arXiv:2412.01897v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2412_01897/` live in `namespace Papers.arxiv_2412_01897` and are
stated on shared Hilbert space, measure-theoretic, trace-class, positive operator-valued measure,
completed Hilbert tensor product, and Weyl canonical commutation relation carriers, proved entirely
under standard Lean axioms:

1. **Definitions (`Papers/arxiv_2412_01897/Defs.lean`)**:
   - Quantum prepare-and-measure strategies `PrepareAndMeasureStrategy X H` consisting of unit state
     preparations `prep : X → H` (`‖prep x‖ = 1`) and a positive operator-valued measure
     `povm : InnerProductSpace.PositiveOperatorMeasure X H`, together with conditional Born outcome
     probabilities `outcomeProb`, exact singleton guessing probabilities `guessingProb`, and
     metric-ball guessing probabilities `ballGuessingProb`.
   - Mixed-state singleton guessing probabilities `mixedGuessingProb` on
     `PaperLib.OperatorIdeal.TraceClassEnd H` interoperating with
     `PaperLib.OperatorIdeal.IsDensityState`.
   - Bipartite tensor-product EPR state vectors `IsEPRStateAt` and `IsEPRState` in the completed
     Hilbert tensor product `InnerProductSpace.HilbertTensorProduct ℂ H_A H_B` with respect to local
     unitary Weyl representations `W_A` and `W_B`.

2. **Section 1: Operational Test of Hilbert Space Separability (`Papers/arxiv_2412_01897/SeparabilityTest.lean`)**:
   - **Theorem 1 (`hilbert_separability_test`)**: On any uncountable measurable
     space `X` whose singletons are measurable, every prepare-and-measure strategy on a separable
     Hilbert space `H` satisfies `{x : X | g(x) ≠ 0}.Countable` (and hence cannot attain `g ≡ 1`),
     whereas on the non-separable Hilbert space `lp (fun _ : X ↦ ℂ) 2` the canonical basis strategy
     `l2Strategy X` attains `g(x) = 1` for every `x : X` (instantiated concretely on `X = ℝ` in
     `hilbert_separability_test_real`).
   - **Mixed-state extension (Footnote 2, `countable_mixedGuessingProb_ne_zero`)**: Countability of
     `{x : X | g(x) ≠ 0}` extends to arbitrary trace-class preparations
     `ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H` (in particular density states
     `PaperLib.OperatorIdeal.IsDensityState`) on a separable Hilbert space `H`.
   - **Finite tensor powers, Fock space, and continuum spin chains (`main.tex:109`)**: Separability
     preservation and countable `{g ≠ 0}` bounds for finite iterated Hilbert tensor powers
     `HilbertTensorPower ℂ H n` (`countable_guessingProb_hilbertTensorPower`) and the completed Fock
     space `lp (fun n : ℕ ↦ HilbertTensorPower ℂ H n) 2` (`countable_guessingProb_fockSpace`),
     contrasted with unit guessing on any Hilbert space admitting a continuum-cardinality Hilbert
     basis (`continuum_basis_unit_guessing`, instantiated on `X = ℝ` and `lp (fun _ : ℕ → Bool ↦ ℂ) 2`
     in `continuum_spinChain_unit_guessing_real`).
   - **Finite-accuracy metric-ball analysis (`main.tex:118` & Footnote 3)**: Attainment of
     `g_ε ≡ 1` on `lp (fun _ : ℕ ↦ ℂ) 2` for every nonempty separable Borel metric space `(X, d)`
     and `ε > 0` (`exists_ballGuessingProb_eq_one_of_separableSpace`), countability on
     `2ε`-separated subsets and Zorn obstruction to `g_ε ≡ 1` on every non-separable metric space
     (`countable_ballGuessingProb_ne_zero_of_separated`,
     `not_forall_ballGuessingProb_eq_one_of_not_separableSpace`), Footnote 3's examples on
     `BMetric.DiscreteMetric ℝ` and `lp (fun _ : ℕ ↦ ℂ) ⊤`, and counterexamples clarifying the
     scale/local-geometry hypotheses (`## Formalization Notes`).

3. **Section 2: Nonexistence of Bipartite EPR Vectors (`Papers/arxiv_2412_01897/EPRImpossibility.lean`)**:
   - **Lemma 3 (`main.tex:147-182`)**: Directional Weyl eigenvector incompatibility in one-parameter
     subgroup, single-basis ray, simultaneous-eigenbasis, and irrational-commutator forms
     (`no_momentum_ray_eigenvector_of_simultaneous_position_basis`,
     `no_momentum_ray_eigenvector_of_position_basis`,
     `no_momentum_eigenvector_of_simultaneous_position_basis`,
     `no_momentum_eigenvector_of_position_basis_irrational`, and their `sin (θ' - θ) ≠ 0` phase-space
     generalizations).
   - **Theorem 2 (`no_epr_state` & `no_epr_state_of_hasEigenvectorBasis`)**:
     Following the paper's phase-shift reduction to `x = p = 0` (`isEPRStateAt_phaseShiftWeyl_left`),
     product Hilbert basis expansion (`epr_productBasis_hasSum`), countable marginal support
     projection (`epr_countable_support_step`), and orthogonal-direction CCR braiding
     (`weyl_orthogonal_matrix_coeff_eq`), if for some `θ ∈ [0, 2π]` (or any `θ : ℝ`) the single
     operator `W_A(cos θ, sin θ)` admits an orthonormal basis of eigenvectors in `H_A`, then
     `HilbertTensorProduct ℂ H_A H_B` contains no EPR state vector (with symmetric party-B version
     `no_epr_state_right`).
   - **Intended-domain and sharpness witnesses (`main.tex:66, 123, 138`)**: Concrete Halvorson
     instantiations (`halvorson_bipartite_no_epr_state`, `halvorson_position_momentum_no_epr_state`,
     `halvorson_momentum_bipartite_no_epr_state`), existence of a unit simultaneous eigenstate of
     local `Q_A` and `P_B` in `positionWeyl ⊗ momentumWeyl`
     (`exists_local_position_momentum_joint_eigenstate`), and existence of a unit simultaneous
     eigenstate of `X_A + X_B` and `P_A - P_B` in a rotated non-bipartite representation on
     `ℓ²(ℝ) ⊗ ℓ²(ℝ)` (`exists_nonbipartite_epr_state`).
